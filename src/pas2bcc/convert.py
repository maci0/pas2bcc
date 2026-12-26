"""Translate unconverted Pascal routines to C, compile via c_build, and report byte-identical matches.

    pas2bcc-convert [UNIT ...] [--show NAME]

Compiles each unit's translations with SPLICE defined and compares code bytes (outside relocations, up to ret)
against the reference EXE. Prints EXACT, diff, or blocking construct per routine.
"""

from __future__ import annotations

import argparse
import collections
import difflib
import itertools
import math
import re
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from pas2bcc.c_build import C_ADDRESS, compile_unit
from pas2bcc.config import load_config
from pas2bcc.ne import load_ne_image, logical_segment_bytes
from pas2bcc.omf import listing, mask, mask_far_calls, read_omf
from pas2bcc.oracle import Oracle
from pas2bcc.pascal import Routine
from pas2bcc.sema import Program
from pas2bcc.sources import c_sources
from pas2bcc.translate import Output, Translator, Unsupported

PRELUDE = '#include "types.h"\n'
ENTER = 0xC8
PUBLIC_NAME = 32  # Borland C++ keeps the first 32 characters of an identifier


COMPILERS = 8  # compiler containers run at once; each batch has its own file names
BATCH_CODE = 24000  # bytes of original code times variants per compiled file
MAX_CODE = 48000  # and per routine
MAX_VARIANTS = 64  # choice vectors tried per routine: all of them up to this many, else a sample


def choice_vectors(points: list[tuple[int, str]]) -> tuple[list[tuple[int, ...]], list[tuple[int, ...]]]:
    """Choice vectors over `(count, kind)` points: uniform-per-kind combinations first, then all others (if <= MAX_VARIANTS) or single-point mutations."""
    kinds: dict[str, int] = {}
    for n, kind in points:
        kinds[kind] = max(n, kinds.get(kind, 0))  # a point with fewer options takes its last one (see choose)
    alike = [tuple(dict(zip(kinds, pick))[kind] for _, kind in points)
             for pick in itertools.product(*map(range, kinds.values()))]
    if math.prod(n for n, _ in points) <= MAX_VARIANTS:
        others = list(itertools.product(*(range(n) for n, _ in points)))
    else:
        zero = (0,) * len(points)
        others = [zero[:b] + (k,) + zero[b + 1:] for b, (n, _) in enumerate(points) for k in range(1, n)]
    return alike, [v for v in others if v not in set(alike)]


def code_length(code: bytes) -> int:
    """The length up to and including the first return: Delphi and Borland code here has only one."""
    size = 0
    for line in listing(code):
        encoded, op = line.split()[:2]
        size += len(encoded) // 2
        if op in ("ret", "retf"):
            return size
    return len(code)


def mnemonics(code: bytes) -> list[str]:
    """The listing without operand bytes, jump targets or data addresses, to compare spellings."""
    return [re.sub(r"^(j\w+|l?call) .*|\[0x\w+\]|\[0\]", r"\1", " ".join(line.split()[1:])) for line in listing(code)]


def addressed(program: Program) -> list[tuple[str, int, Routine]]:
    out: list[tuple[str, int, Routine]] = []
    for name, unit in program.units.items():
        for r in unit.implementation:
            if isinstance(r, Routine) and r.address is not None:
                out.append((name, r.address, r))
    return out


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("units", nargs="*", help="Pascal unit names (default: all)")
    parser.add_argument("--root", type=Path, help="project root directory")
    parser.add_argument("--original", type=Path, help="reference NE executable")
    parser.add_argument("--work", type=Path, help="working directory for oracle cache and listings")
    parser.add_argument("--entry-dpr", help="entry .DPR filename limiting parsed Pascal units")
    parser.add_argument("--converted", action="store_true",
                        help="translate the routines already present in C instead: measures the translator where a "
                             "matching C is known to exist")
    parser.add_argument("--show", action="append", default=[], help="print C and listings for this routine")
    args = parser.parse_args(argv)
    cfg = load_config(args.root)
    root = cfg.require_root()
    work_dir = args.work or cfg.convert_dir
    original_exe = args.original or cfg.original_exe
    entry_dpr = args.entry_dpr if args.entry_dpr is not None else cfg.entry_dpr
    done = {int(a, 16) for f in c_sources(cfg.c_root).values() for a in C_ADDRESS.findall(f.read_text(encoding="latin-1"))}
    oracle = Oracle(work_dir / "oracle.json", work_dir / "probe", delphi_image=cfg.delphi_image)
    program = Program(cfg.pas_root, oracle=oracle, entry_dpr=entry_dpr)
    routines = addressed(program)
    starts = sorted({addr for _, addr, _ in routines})
    image = load_ne_image(original_exe)
    segments: dict[int, bytes] = {}

    def reference(address: int) -> bytes:
        seg = address >> 16
        raw = segments.setdefault(seg, logical_segment_bytes(image, seg))
        end = next((a & 0xFFFF for a in starts if a > address and a >> 16 == seg), len(raw))
        return raw[address & 0xFFFF:end] + (b"\0\0" if end == len(raw) else b"")  # the file drops a segment's last zeros

    def literals(address: int):
        """text -> offset of the string constant Delphi put between the previous routine's code and address"""
        seg, at = address >> 16, address & 0xFFFF
        reference(address)
        before = max((a & 0xFFFF for a in starts if a < address and a >> 16 == seg), default=0)
        region = segments[seg][before:at]
        def find(text: str) -> int | None:
            k = region.rfind(bytes([len(text)]) + text.encode("latin-1")) if text and len(text) <= 255 else -1
            return before + k if k >= 0 else None
        return find

    def is_far(symbol) -> bool:
        value = symbol.value
        if isinstance(value, Routine) and value.address is not None:
            # the first return: the next routine's jump table may follow the code
            return next((op == "retf" for x in listing(reference(value.address))
                         if (op := x.split()[1]) in ("ret", "retf")), True)
        return True

    work_dir.mkdir(parents=True, exist_ok=True)
    blocked: collections.Counter[str] = collections.Counter()
    results: dict[str, int] = collections.Counter()
    by_unit: dict[str, list] = collections.defaultdict(list)
    shared: dict[str, Output] = collections.defaultdict(Output)  # per unit: one struct name per record type
    for unit, addr, r in routines:
        if (addr in done) != args.converted or args.units and unit not in [u.lower() for u in args.units]:
            continue
        out = shared[unit]
        snap = (dict(out.externs), dict(out.structs), dict(out.struct_names), len(out.types), set(out.variants))
        try:
            first = Translator(program, unit, r, out, is_far, literal=literals(addr))
            first.translate()
            variants = []
            alike, single = choice_vectors(first.points)
            for vectors in (alike, single):
                spelled = []
                for c in vectors:
                    vout = Output(
                        externs=dict(snap[0]),
                        structs=dict(snap[1]),
                        struct_names=dict(snap[2]),
                        types=list(out.types[:snap[3]]),
                        variants=set(snap[4]),
                    )
                    try:
                        spelled.append((c, Translator(program, unit, r, vout, is_far, c, literals(addr)).translate(), vout))
                    except Unsupported:
                        continue
                seen = {text for _, text, _ in variants}
                for spelling in spelled:
                    if spelling[1] not in seen:
                        seen.add(spelling[1])
                        variants.append(spelling)
            if not variants:
                raise Unsupported("all choice variants unsupported")
        except Unsupported as e:
            out.externs, out.structs, out.struct_names = snap[0], snap[1], snap[2]
            del out.types[snap[3]:]
            out.variants = snap[4]
            blocked[str(e)] += 1
            continue
        ref = reference(addr)
        del variants[max(1, MAX_CODE // max(1, len(ref))):]
        frame = f"/* FRAME {ref[1] | ref[2] << 8} */\n" if len(ref) >= 3 and ref[0] == ENTER else ""
        by_unit[unit].append((len(by_unit[unit]), r, variants, frame))
    batches = []
    for unit, items in sorted(by_unit.items()):  # one object holds under 64K of code
        size = BATCH_CODE
        for item in items:
            code = len(reference(item[1].address)) * len(item[2])
            if size + code > BATCH_CODE:
                batches.append((unit, f"{unit.upper()[:5]}{len(batches):03d}", []))
                size = 0
            batches[-1][2].append(item)
            size += code
    refusals: dict[tuple[str, str], str] = {}

    def build(batch: tuple) -> dict | str:
        """The batch's compiled routines, or the compiler's output when it rejects the file. Spellings an error names
        are dropped and the rest compiled again."""
        unit, stem, items = batch
        structs: dict[str, str] = {}
        externs: dict[str, str] = {}
        bodies: dict[str, str] = {}
        for k, r, variants, frame in items:
            name = r.header.name.replace(".", "__")
            chain = "" if "('case', " in repr(r.body) else "/* IF CHAIN */\n"  # asmopt.py may not make one a `case`
            for v, (_, text, out) in enumerate(variants):
                structs.update(out.structs)
                externs.update(out.externs)
                text = text.replace(f" {name}(", f" CV{k}_{v}(", 1)  # one public per variant
                bodies[f"CV{k}_{v}"] = f"#ifdef SPLICE\n/* ADDRESS: MAIN {r.address:#010x} */\n{chain}{frame}{text}\n#endif\n"
        work = work_dir / stem.lower()  # its own directory
        work.mkdir(exist_ok=True)
        source = work / f"{stem}.c"
        while True:
            source.write_text(PRELUDE + "\n".join(structs.values()) + "\n" + "\n".join(externs.values()) + "\n\n"
                              + "\n".join(bodies.values()), encoding="latin-1")
            try:
                return read_omf(compile_unit(root, source, stem.lower(), work, ("SPLICE",), work_dir / "listings", config=cfg))
            except (SystemExit, ValueError) as e:
                rejected = {n for line in str(e).splitlines() if "rror" in line or "FRAME" in line
                            for n in re.findall(r"\bCV\d+_\d+\b", line)} & set(bodies)
                if not rejected or len(rejected) == len(bodies):
                    return str(e)
                for n in rejected:
                    del bodies[n]
                    refusals[n, stem] = next(x.strip() for x in str(e).splitlines() if re.search(rf"\b{n}\b", x))

    built = []
    retry_idx = 0
    with ThreadPoolExecutor(COMPILERS) as pool:
        while batches:
            retry = []
            for (unit, stem, items), objects in zip(batches, pool.map(build, batches), strict=True):
                if isinstance(objects, str) and len(items) > 1:  # find the routines Borland rejects: each alone
                    for item in items:
                        retry.append((unit, f"R{retry_idx:05d}", [item]))
                        retry_idx += 1
                else:
                    built.append((unit, stem, items, objects))
            batches = retry
    for unit, stem, items, objects in built:
        if isinstance(objects, str):
            errors = [line for line in objects.splitlines() if "rror" in line]
            print(f"  {unit}:{items[0][1].address:#010x} {items[0][1].header.name:40} compile failed: {(errors or objects.splitlines())[:1]}")
            blocked["C compile error"] += 1
            continue
        compiled = {k.upper(): v for k, v in objects.items()}
        for k, r, variants, _ in items:
            want = reference(r.address)
            verdict, shown, closest = "diff", None, -1.0
            for v, (_choices, text, _) in enumerate(variants):
                hit = compiled.get(f"CV{k}_{v}")
                if hit is None:
                    continue
                code, relocated, _ = hit
                code = code[:code_length(code)]  # the next variant's jump table may follow
                if shown is None or (r.header.name in args.show or args.show == ["all"]):  # show the spelling closest to the original
                    likeness = difflib.SequenceMatcher(None, mnemonics(want), mnemonics(code), False).ratio()
                    if likeness > closest:
                        shown, closest = (text, code), likeness
                # Delphi's only return ends the code; the next routine's jump table or constants may follow it
                head = want[:len(code)]
                if code and len(code) <= len(want) and mask(mask_far_calls(head), relocated) == mask(mask_far_calls(code), relocated):
                    verdict, shown = "EXACT", (text, code)
                    break
            if shown is None:
                verdict = "rejected"  # the compiler or asmopt refused every spelling
            results[verdict] += 1
            print(f"  {unit}:{r.address:#010x} {r.header.name:40} {verdict}"
                  + (f" (variant {v + 1} of {len(variants)})" if verdict == "EXACT" and v else ""))
            if shown is None:
                print(f"      {refusals.get((f'CV{k}_0', stem), '')}")
            if (r.header.name in args.show or args.show == ["all"]) and shown is not None:
                print(shown[0])
                for a, b in itertools.zip_longest(listing(want), listing(shown[1]), fillvalue=""):
                    print(f"      {a:44} | {b}")
    print("blocked:")
    for reason, n in blocked.most_common(25):
        print(f"  {n:4} {reason}")
    print(" ".join(f"{k} {v}" for k, v in results.items()), f"blocked {sum(blocked.values())}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
