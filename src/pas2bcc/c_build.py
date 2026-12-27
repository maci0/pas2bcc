"""Build executables with Pascal routines lowered from C through Borland C++ 3.1.

    pas2bcc-build [--target main|english]
    pas2bcc-build --check [--show] [--edition english] [UNIT ...]

Each `<c_root>/<area>/<name>.c` declares its unit on line 1 (`/* ANIM.PAS: ... */`) and covers an ascending
`/* ADDRESS: MAIN 0x........ */` suffix of `<pas_root>/<UNIT>.PAS` (incl. nested routines; non-suffixes fail).
Pipeline per unit: Borland C++ `-S` -> `asmopt.py` -> `wasm` (iterated with `reach.py`) -> `delphify.py`.
Stages in `<stage_dir>`, swaps bodies to `external` + `{$L}`, runs `build_script`, and verifies SHA-256 against `status_file`.
"""

from __future__ import annotations

import argparse
import dataclasses
import functools
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import threading
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from pas2bcc.arms import spell_arms
from pas2bcc.based import spell_based
from pas2bcc.callees import verify_callees
from pas2bcc.cases import edition, spell_cases
from pas2bcc.cells import spell_cells
from pas2bcc.config import (
    DEFAULT_BORLAND_FLAGS,
    DEFAULT_BORLAND_IMAGE,
    DEFAULT_SKIP_DIRS,
    DEFAULT_TARGETS,
    DEFAULT_WATCOM_IMAGE,
    ProjectConfig,
    find_root,
    load_config,
)
from pas2bcc.editions import CODE_TEXT, EDITIONS, TEXT_BASE, compare, name_conflicts, place_texts, spell_texts
from pas2bcc.filler import (
    ALIAS,
    ALIAS_TYPE,
    BARE_OVERHEAD,
    BASM_IDENTIFIER,
    BLOCK_END,
    CLASS_TEST_SIZE,
    C_ADDRESS,
    DATA_READ_SIZE,
    DEFINE,
    EXTERNAL,
    FAR_CALL,
    FAR_CALL_SIZE,
    FILLER_BYTE,
    FRAME_OVERHEAD,
    INCLUDE,
    KEEP_LITERAL,
    LITERAL_OFFSET,
    LOCATION_OFFSET,
    LOCATION_SEGMENT,
    MOV_IMMEDIATE_SIZE,
    NAMED_ROUTINE,
    NEAR_CALL,
    NEAR_CALL_SIZE,
    OBJECT_TEST_SIZE,
    PASCAL_BARE_OVERHEAD,
    PAS_ADDRESS,
    POINTER_PAIR,
    PROPERTY_SETTERS,
    PUSH_CS,
    RESULT_OVERHEAD,
    SIGNIFICANT,
    SOLE_BUILTINS,
    SOURCE_FAR_POINTER,
    SOURCE_SELECTOR,
    SYSTEM_STAND_IN,
    TOP_ROUTINE,
    TYPED_CONSTANT,
    VMT_SUFFIX,
    check_literals,
    code_literals,
    data_reads,
    fill_unit,
    filler_calls,
    flatten,
    is_statement,
    literal_macros,
    literal_size,
    own_imports,
    plain_types,
    routine_span,
    shorten_long_names,
    swap_unit,
    table_literal,
    target_of,
    type_of_vmt,
    used_units,
    with_table,
)
from pas2bcc.link import Routine, Segment, link_routine, read_symbols
from pas2bcc.locals import spell_locals
from pas2bcc.loops import spell_out
from pas2bcc.ne import SEGMENT_HAS_RELOCATIONS, load_ne_image, logical_segment_bytes, walk_fixup_chain
from pas2bcc.objects import spell_objects
from pas2bcc.omf import LEADING, detached_tables, fixup_targets, listing, mask, mask_far_calls, read_omf, table_places
from pas2bcc.operands import spell_operands
from pas2bcc.oracle import Oracle
from pas2bcc.reach import widen
from pas2bcc.results import spell_results
from pas2bcc.sources import c_sources, unit_of
from pas2bcc.stores import spell_stores
from pas2bcc.sums import spell_sums

PACKAGE_DIR = Path(__file__).resolve().parent
BORLAND_IMAGE = DEFAULT_BORLAND_IMAGE
WATCOM_IMAGE = DEFAULT_WATCOM_IMAGE
BORLAND_FLAGS = list(DEFAULT_BORLAND_FLAGS)
SKIP = set(DEFAULT_SKIP_DIRS)
TARGETS = dict(DEFAULT_TARGETS)
COMPILERS = 8

__all__ = [
    "ALIAS", "ALIAS_TYPE", "BARE_OVERHEAD", "BASM_IDENTIFIER", "BLOCK_END",
    "BORLAND_FLAGS", "BORLAND_IMAGE", "CLASS_TEST_SIZE", "COMPILERS",
    "C_ADDRESS", "DATA_READ_SIZE", "DEFINE", "EXTERNAL", "FAR_CALL",
    "FAR_CALL_SIZE", "FILLER_BYTE", "FRAME_OVERHEAD", "INCLUDE",
    "KEEP_LITERAL", "LITERAL_OFFSET", "LOCATION_OFFSET", "LOCATION_SEGMENT",
    "MOV_IMMEDIATE_SIZE", "NAMED_ROUTINE", "NEAR_CALL", "NEAR_CALL_SIZE",
    "OBJECT_TEST_SIZE", "PACKAGE_DIR", "PASCAL_BARE_OVERHEAD", "PAS_ADDRESS",
    "POINTER_PAIR", "PROPERTY_SETTERS", "PUSH_CS", "RESULT_OVERHEAD",
    "SIGNIFICANT", "SKIP", "SOLE_BUILTINS", "SOURCE_FAR_POINTER",
    "SOURCE_SELECTOR", "SYSTEM_STAND_IN", "TARGETS", "TOP_ROUTINE",
    "TYPED_CONSTANT", "VMT_SUFFIX", "WATCOM_IMAGE",
    "check", "check_edition", "check_literals", "code_literals",
    "compile_unit", "data_reads", "fill_unit", "filler_calls", "flatten",
    "german_segment", "is_statement", "link_into", "literal_macros",
    "literal_size", "main", "own_imports", "plain_types", "project_root",
    "record_keepers", "routine_span", "shorten_long_names", "splice",
    "swap_unit", "table_literal", "target_of", "type_of_vmt", "unit_segment",
    "used_units", "with_table", "with_texts",
]


def project_root() -> Path:
    root = find_root()
    if root is not None:
        return root
    raise SystemExit(
        "Project root not found (create pas2bcc.toml or rebrew-project.toml, "
        f"or set PAS2BCC_ROOT) above {Path.cwd()}"
    )


@functools.cache
def _original_segment(original_exe: Path, index: int) -> bytes:
    return logical_segment_bytes(load_ne_image(original_exe), index)


def german_segment(index: int, original_exe: Path | None = None) -> bytes:
    """Return expanded bytes for segment `index` of the reference NE executable."""
    exe = original_exe if original_exe is not None else load_config().original_exe
    return _original_segment(exe.resolve(), index)


def with_texts(
    source: Path,
    defines: tuple[str, ...],
    *,
    config: ProjectConfig | None = None,
    spell_code_texts: bool = False,
) -> str:
    """The C of `source` for `defines` in one file, with string constants resolved to offsets."""
    cfg = config if config is not None else load_config()
    text = plain_types(edition(flatten(source, c_root=cfg.c_root, c_include=cfg.c_include), defines))
    if spell_code_texts or "ENGLISH" in defines or "SPLICE" not in defines:
        return spell_texts(text)[0]
    text = place_texts(text, unit_segment(source, cfg.original_exe))
    if lost := CODE_TEXT.search(text):
        raise SystemExit(f"{source.name}: the original has no {lost[0]} before the routine")
    return text


def unit_segment(source: Path, original_exe: Path | None = None) -> bytes:
    """The reference executable's segment bytes for `source`'s unit."""
    first = C_ADDRESS.search(source.read_text(encoding="latin-1"))
    return german_segment(int(first[1], 16) >> 16, original_exe=original_exe) if first else b""


def _obj_cache_sources(package_dir: Path = PACKAGE_DIR) -> list[Path]:
    """Return every backend Python file that affects `.asm` -> `.obj` lowering."""
    return [*sorted(package_dir.glob("asmopt*.py")), package_dir / "reach.py", package_dir / "delphify.py"]


def compile_unit(
    root: Path,
    source: Path,
    name: str,
    work: Path,
    defines: tuple[str, ...] = (),
    cache: Path | None = None,
    *,
    config: ProjectConfig | None = None,
    spell_code_texts: bool = False,
) -> Path:
    """Compile a C file to a Delphi-shaped OMF object `work/<name>[-<define initials>].obj`."""
    work = work.resolve()
    cfg = config if config is not None else load_config(root)
    borland_image = cfg.borland_image
    watcom_image = cfg.watcom_image
    borland_flags = list(cfg.borland_flags)
    bcc_asm = PACKAGE_DIR / "bcc-asm.sh"
    asmopt_py = PACKAGE_DIR / "asmopt.py"
    delphify_py = PACKAGE_DIR / "delphify.py"

    stem = name + "".join(f"-{d[0].lower()}" for d in defines)
    # Borland compares 32 characters of a name, but all of one that straddles its input buffer
    lowered = with_texts(source, defines, config=cfg, spell_code_texts=spell_code_texts)
    for pass_fn in (
        spell_objects,
        spell_based,
        spell_sums,
        spell_arms,
        spell_results,
        spell_locals,
        spell_out,
        spell_cases,
        spell_stores,
        spell_operands,
        spell_cells,
    ):
        lowered = pass_fn(lowered)
    text = re.sub(r"\b([A-Za-z_]\w{31})\w+", r"\1", lowered)
    (work / f"{stem}.c").write_text(text, encoding="latin-1")
    tmp_tag = f".{stem}.{os.getpid()}.{threading.get_ident()}"

    def run(*argv: str, include_log: bool = False) -> None:
        result = subprocess.run(argv, capture_output=True, text=True, check=False)
        if result.returncode:
            log = work / f"{stem}.log"
            extra = log.read_text(errors="replace") if include_log and log.is_file() else ""
            detail = result.stdout + result.stderr + extra
            raise SystemExit(f"{source.name}: {argv[0]} {' '.join(argv[-2:])} failed\n{detail}")

    # Borland C++ and wasm are DOS/Linux tools in Docker images; no in-process API exists.
    inputs = "\0".join([borland_image, *borland_flags, *defines, bcc_asm.read_text(), (work / f"{stem}.c").read_text("latin-1")])
    kept = cache / f"{hashlib.sha256(inputs.encode()).hexdigest()}.asm" if cache is not None else None
    refused = kept.with_suffix(".log") if kept is not None else None
    if refused is not None and refused.is_file():
        raise SystemExit(refused.read_text())
    if kept is not None and kept.is_file():
        shutil.copyfile(kept, work / f"{stem}.asm")
    else:
        (work / f"{stem}.log").unlink(missing_ok=True)
        try:
            run("docker", "run", "--rm", "--entrypoint", "sh", "-v", f"{work}:/work", "-v", f"{bcc_asm}:/bcc-asm.sh",
                "-w", "/work", borland_image, "/bcc-asm.sh", f"{stem}.c", *borland_flags, *(f"-D{d}" for d in defines),
                include_log=True)
        except SystemExit as e:
            if refused is not None and re.search(r"^Error ", str(e), re.M):  # the compiler's verdict, not Docker's
                refused.parent.mkdir(parents=True, exist_ok=True)
                partial = refused.with_suffix(f"{tmp_tag}.log")
                partial.write_text(str(e))
                partial.replace(refused)
            raise
        if kept is not None:
            kept.parent.mkdir(parents=True, exist_ok=True)
            partial = kept.with_suffix(tmp_tag)
            shutil.copyfile(work / f"{stem}.asm", partial)
            partial.replace(kept)
    key = "\0".join([inputs, watcom_image, *(p.read_text() for p in _obj_cache_sources())])
    built = cache / f"{hashlib.sha256(key.encode()).hexdigest()}.obj" if cache is not None else None
    if built is not None and built.is_file():
        shutil.copyfile(built, work / f"{stem}.obj")  # callees.py reads the objects from work
        return work / f"{stem}.obj"
    run(sys.executable, str(asmopt_py), str(work / f"{stem}.asm"), str(work / f"{stem}-opt.asm"),
        str(work / f"{stem}.c"), *(["--splice"] if "SPLICE" in defines else []))
    listing_path = work / f"{stem}-opt.asm"
    while True:  # each round only lengthens jumps, so it ends
        run("docker", "run", "--rm", "--entrypoint", "wasm", "-v", f"{work}:/w", "-w", "/w", watcom_image, "-q",
            f"-fo=/w/{stem}-w.obj", listing_path.name)
        routines = {n: code for n, (code, _, _) in read_omf(work / f"{stem}-w.obj").items()}
        if (longer := widen(listing_path.read_text("latin-1"), routines)) is None:
            break
        listing_path.write_text(longer, encoding="latin-1")
    run(sys.executable, str(delphify_py), str(work / f"{stem}-w.obj"), str(work / f"{stem}.obj"))
    if built is not None:
        built.parent.mkdir(parents=True, exist_ok=True)
        partial = built.with_suffix(tmp_tag)
        shutil.copyfile(work / f"{stem}.obj", partial)
        partial.replace(built)
    return work / f"{stem}.obj"


def splice(exe: Path, routines: list[tuple[int, bytes, set[int]]]) -> None:
    """Overwrite each routine's MAIN address in `exe`, preserving relocated bytes."""
    image = load_ne_image(exe)
    data = bytearray(exe.read_bytes())
    for address, code, relocated in routines:
        file_offset, length, _ = image.segments[address >> 16]
        start = address & 0xFFFF
        stored = max(0, length - start)
        if any(code[stored:]):  # the loader zero-fills past the stored bytes; only zeros may go there
            raise SystemExit(f"{address:#010x}: {len(code)} bytes run past segment end {length:#x}")
        code = code[:stored]
        for i, byte in enumerate(code):
            if i not in relocated:
                data[file_offset + start + i] = byte
    exe.write_bytes(bytes(data))


def record_keepers(
    candidates: dict[int, tuple[Path, Routine]],
    created: dict[int, set[tuple]],
    *,
    original_exe: Path | None = None,
) -> set[int]:
    """Filler candidates to keep spliced so DCC still emits every relocation record of the original."""
    exe = original_exe if original_exe is not None else load_config().original_exe
    image = load_ne_image(exe)
    spans: dict[int, list[tuple[int, int, int]]] = {}
    for address, (_, routine) in candidates.items():
        spans.setdefault(routine.segment, []).append((routine.offset, routine.offset + len(routine.code), address))
    keep: set[int] = set()
    for segment, ranges in spans.items():
        raw = image.seg_bytes(segment - 1)
        for location, fixup in image.fixup_records(segment - 1):
            key = (fixup.address_type & 0xF, fixup.relocation_type & 3, fixup.target, fixup.addend)
            if key in created.get(segment, ()):
                continue
            chain = [location] if fixup.relocation_type & 4 else list(walk_fixup_chain(raw, location))
            owners = [next((a for lo, hi, a in ranges if lo <= site < hi), None) for site in chain]
            if owners and all(o is not None for o in owners) and owners[0] is not None:
                keep.add(owners[0])
    return keep


def link_into(exe: Path, routines: list[Routine], symbols: dict[str, tuple[int, int, int]]) -> None:
    """Write each C routine and its relocations into the filler DCC left at its address (see `link.py`)."""
    image = load_ne_image(exe)
    data = bytearray(exe.read_bytes())
    segments: dict[int, Segment] = {}
    for routine in routines:
        record = image.segment_records[routine.segment - 1]
        segment = segments.setdefault(
            routine.segment,
            Segment(data, record.file_offset, record.length, has_relocations=bool(record.flags & SEGMENT_HAS_RELOCATIONS)),
        )
        link_routine(segment, routine, symbols)
    for segment in segments.values():
        segment.relink()
    exe.write_bytes(bytes(data))


def check(root: Path, objects: dict[Path, Path], show: bool, *, original_exe: Path | None = None) -> bool:
    """Compare each compiled routine with its reference bytes; True when all match."""
    exe = original_exe if original_exe is not None else load_config(root).original_exe
    image = load_ne_image(exe)
    ok = True
    for source, obj in objects.items():
        addresses = [int(a, 16) for a in C_ADDRESS.findall(source.read_text(encoding="latin-1"))]
        routines = sorted(read_omf(obj).items(), key=lambda kv: kv[1][2])
        if len(routines) != len(addresses):
            raise SystemExit(f"{source.name}: {len(addresses)} ADDRESS comments, {len(routines)} public routines")
        for address, (name, (code, relocated, _)) in zip(addresses, routines):
            segment, offset = address >> 16, address & 0xFFFF
            # Bytes past the stored segment are zero-filled by the loader up to its allocation.
            reference = logical_segment_bytes(image, segment)[offset:offset + len(code)].ljust(len(code), b"\0")
            want = mask(mask_far_calls(reference), relocated)
            got = mask(mask_far_calls(code), relocated)
            ok &= want == got
            print(f"  {unit_of(source)}:{address:#010x} {name:32} {'EXACT' if want == got else 'diff'}")
            if show and want != got:
                for left, right in zip(listing(want) + [""] * 60, listing(got) + [""] * 60):
                    if left or right:
                        print(f"      {left:44} | {right}")
    return ok


def check_edition(
    root: Path,
    name: str,
    sources: list[Path],
    work: Path,
    cache: Path,
    *,
    config: ProjectConfig | None = None,
) -> bool:
    """Compare the C routines of another edition with its code; True when all match."""
    cfg = config if config is not None else load_config(root)
    editions = cfg.editions if cfg.editions else EDITIONS
    exe, map_file, defines = editions[name]
    exe_path, map_path = cfg.resolve(exe), cfg.resolve(map_file)
    if missing := [str(p) for p in (exe_path, map_path) if not p.is_file()]:
        raise SystemExit(f"--edition {name} needs {', '.join(missing)}")

    def compiled(source: Path) -> tuple[Path, bytes]:
        obj = compile_unit(root, source, unit_of(source).lower(), work, defines, cache, config=cfg, spell_code_texts=True)
        return obj, unit_segment(source, cfg.original_exe).ljust(TEXT_BASE, b"\0") + spell_texts(
            edition(flatten(source, c_root=cfg.c_root, c_include=cfg.c_include), defines)
        )[1]

    with ThreadPoolExecutor(cfg.compilers) as pool:
        objects = dict(zip(map(unit_of, sources), pool.map(compiled, sources), strict=True))
    found = compare(exe_path, map_path, objects)
    for unit, rows in found.items():
        for routine, span in rows:
            print(f"  {unit}:{routine:32} " + (f"EXACT at {span.segment + 1:04X}:{span.start:04X}" if span else "diff"))
    total, same = sum(map(len, found.values())), sum(span is not None for rows in found.values() for _, span in rows)
    print(f"{name}: {same} of {total} routines match")
    names, conflicts = name_conflicts(exe_path, objects, found)
    print("\n".join([*conflicts, f"{names} names called or read, {len(conflicts)} conflicts"]))
    return same == total and not conflicts


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--root", type=Path, help="project root directory")
    parser.add_argument("--original", type=Path, help="reference NE executable")
    parser.add_argument("--work", type=Path, help="output directory for compiled objects")
    parser.add_argument("--stage", type=Path, help="staging directory for full builds")
    parser.add_argument("--cache", type=Path, help="cache directory for Borland listings and objects")
    parser.add_argument("--target", action="append", help="build target (default: all configured targets)")
    parser.add_argument("--check", action="store_true", help="compare routines with the reference, no EXE build")
    parser.add_argument("--edition", help="with --check: check another configured edition")
    parser.add_argument("--show", action="store_true", help="with --check: listings for mismatches")
    parser.add_argument("units", nargs="*", help="Pascal units to check, as DUMMY (default: all)")
    args = parser.parse_args(argv)
    cfg = load_config(args.root)
    if args.original is not None:
        cfg = dataclasses.replace(cfg, original_exe=args.original)
    root = cfg.require_root()
    original_exe = cfg.original_exe
    stage = (args.stage or cfg.stage_dir).resolve()
    work = (args.work or cfg.work_dir).resolve()
    cache = args.cache or cfg.cache_dir
    targets = cfg.targets or TARGETS
    editions = cfg.editions or EDITIONS
    if args.target and (bad := [t for t in args.target if t not in targets]):
        parser.error(f"unknown target(s): {', '.join(bad)} (available: {', '.join(targets)})")
    if args.edition and args.edition not in editions:
        parser.error(f"unknown edition: {args.edition} (available: {', '.join(editions)})")
    shutil.rmtree(work, ignore_errors=True)
    work.mkdir(parents=True)
    all_sources = c_sources(cfg.c_root)
    wanted = {u.upper() for u in args.units}
    if wanted - all_sources.keys():
        raise SystemExit(f"no C for {', '.join(sorted(wanted - all_sources.keys()))}")
    sources = [s for u, s in all_sources.items() if not wanted or u in wanted]
    if args.edition and not args.check:
        parser.error("--edition needs --check")
    if args.edition:
        return 0 if check_edition(root, args.edition, sources, work, cache, config=cfg) else 1
    if args.check:
        with ThreadPoolExecutor(cfg.compilers) as pool:
            objects = pool.map(
                lambda s: compile_unit(root, s, unit_of(s).lower(), work, ("SPLICE",), cache, config=cfg),
                sources,
            )
            return 0 if check(root, dict(zip(sources, objects, strict=True)), args.show, original_exe=original_exe) else 1
    shutil.rmtree(stage, ignore_errors=True)
    stage_skip = {stage.relative_to(root).parts[0]} if stage.is_relative_to(root) else set()
    shutil.copytree(root, stage, ignore=lambda d, names: (cfg.skip_dirs | stage_skip) & set(names) if Path(d) == root else ())
    pas_rel = cfg.pas_root.relative_to(root) if cfg.pas_root.is_relative_to(root) else Path("src/main")
    data_rel = cfg.data_root.relative_to(root) if cfg.data_root.is_relative_to(root) else Path("src/data")
    if pas_rel != data_rel:
        for include in (stage / data_rel).glob("*.INC"):
            shutil.copyfile(include, stage / pas_rel / include.name)
    total = 0
    spliced: list[tuple[int, bytes, set[int]]] = []
    candidates: dict[int, tuple[Path, Routine]] = {}
    original = load_ne_image(original_exe)
    tables: dict[int, list[Routine]] = {}
    literals: dict[int, list[str]] = {}
    counts: dict[str, tuple[int, int]] = {}
    seen_inc: dict[str, str] = {}
    with ThreadPoolExecutor(cfg.compilers) as pool:
        jobs = [(s, defines) for s in sources for defines in ((), ("SPLICE",))]
        objects = dict(zip(
            jobs,
            pool.map(lambda j: compile_unit(root, j[0], unit_of(j[0]).lower(), work, j[1], cache, config=cfg), jobs),
            strict=True,
        ))
    for source in sources:
        unit_name = unit_of(source)
        unit = stage / pas_rel / f"{unit_name}.PAS"
        if not unit.is_file():
            raise SystemExit(f"{source.name}: no unit {unit.name}")
        addresses = [int(a, 16) for a in C_ADDRESS.findall(source.read_text(encoding="latin-1"))]
        # Rebrew stages only .pas/.dcu/.dfm/.res/.inc siblings, and DOSBox needs 8.3 names.
        german, english = f"C{unit_name[:7]}.INC", f"E{unit_name[:7]}.INC"
        if german in seen_inc and seen_inc[german] != unit_name:
            raise SystemExit(f"{unit_name} and {seen_inc[german]} collide on 8.3 object filename {german}")
        seen_inc[german] = unit_name
        german_obj = objects[source, ()]
        linked_names = set(read_omf(german_obj))
        everything = sorted(read_omf(objects[source, ("SPLICE",)]).items(), key=lambda kv: kv[1][2])
        if len(everything) != len(addresses):
            raise SystemExit(f"{source.name}: {len(addresses)} ADDRESS comments, {len(everything)} routines with SPLICE")
        text = unit.read_bytes().decode("latin-1")
        tops = {int(m.group(1), 16) for m in TOP_ROUTINE.finditer(text)
                if len(PAS_ADDRESS.findall(text, m.start(), routine_span(text, m.start(2))[1])) == 1}
        c_text = place_texts(edition(source.read_text(encoding="latin-1"), ("SPLICE",)), unit_segment(source, original_exe))
        bodies = {a: BLOCK_END.split(body)[0] for a, body in zip(addresses, C_ADDRESS.split(c_text)[2::2])}
        literal = literal_macros(c_text)
        sizes = {a: len(code) for a, (_, (code, _, _)) in zip(addresses, everything)}
        starts = sorted(int(x, 16) for x in PAS_ADDRESS.findall(text))
        sites = fixup_targets(work / f"{unit_name.lower()}-s.obj")
        local = {start: ((a >> 16) + 1, a & 0xFFFF) for a, (_, (_, _, start)) in zip(addresses, everything)}
        if len(first := read_omf(work / f"{unit_name.lower()}-s.obj", leading=True)) > len(everything):
            everything.insert(0, (LEADING, first[LEADING]))
            lead_off = ((addresses[0] & 0xFFFF) - len(first[LEADING][0]) - 1) & 0xFFFF
            addresses.insert(0, (addresses[0] & ~0xFFFF) | lead_off)
        for i, cut in detached_tables(addresses, everything).items():
            name, (code, relocated, start) = everything[i]
            a, segment = addresses[i + 1], (addresses[i + 1] >> 16) + 1
            tables[a] = []
            for first_byte, stop, place in table_places(original.seg_bytes(segment - 1), a, everything[i + 1][1], start + len(code)):
                local[first_byte] = segment, place
                here = range(first_byte - start, stop - start)
                tables[a].append(Routine(segment, place, code[here.start:here.stop],
                                         [(p - here.start, callee, loc, rel) for p, callee, loc, rel in sites.get(name, []) if p in here], local,
                                         {p - here.start for p in relocated if p in here}))
            sites[name] = [f for f in sites.get(name, []) if f[0] < cut]
            everything[i] = name, (code[:cut], {p for p in relocated if p < cut}, start)
            sizes[addresses[i]] = cut
        if everything and everything[0][0] == LEADING:
            del everything[0], addresses[0]
        for a, (name, (code, relocated, _)) in zip(addresses, everything):
            if name in linked_names:
                continue
            kept = None
            reserved = sum(len(t.code) for t in tables.get(a, []))
            if a in tops and literal.search(bodies[a]):
                before = max((x for x in starts if x < a and x >> 16 == a >> 16), default=None)
                gap = a - before - sizes[before] - reserved if before in sizes else None
                if gap is None and (offsets := [int(x, 16) for x in LITERAL_OFFSET.findall(bodies[a])]):
                    gap = (a & 0xFFFF) - min(offsets) - reserved
                if gap is None or gap > 0:
                    kept = code_literals(text, a, gap)
            if a in tops and (kept or not literal.search(bodies[a])):
                spelled = [table_literal(len(t.code), k) for k, t in enumerate(tables.get(a, []))]
                for t, table in sorted(zip(tables.get(a, []), spelled), key=lambda pair: -pair[0].offset):
                    kept = with_table(kept or [], table, (a & 0xFFFF) - t.offset)
                if kept:
                    check_literals(original.seg_bytes(a >> 16), a, kept, spelled)
                    literals[a] = kept
                candidates[a] = (unit, Routine((a >> 16) + 1, a & 0xFFFF, code, sites.get(name, []), local, relocated))
            else:
                spliced.append((a, code, relocated))
        total += len(addresses)
        addresses = [a for a, (name, _) in zip(addresses, everything) if name in linked_names]
        counts[unit_name] = (len(everything), len(addresses))
        if not addresses:
            continue
        shutil.copy(german_obj, unit.parent / german)
        english_obj = compile_unit(root, source, unit_name.lower(), work, ("ENGLISH",), cache, config=cfg)
        if read_omf(english_obj):
            shutil.copy(english_obj, unit.parent / english)
            link = f"{{$IFDEF ENGLISH}}{{$L {english}}}{{$ELSE}}{{$L {german}}}{{$ENDIF}}"
        else:
            link = f"{{$IFNDEF ENGLISH}}{{$L {german}}}{{$ENDIF}}"
        try:
            text = swap_unit(unit.read_bytes().decode("latin-1"), addresses, link)
        except SystemExit as e:
            raise SystemExit(f"{source.name}: {e}") from None
        unit.write_bytes(text.encode("latin-1"))
    symbols_path = work / "symbols.txt" if args.work else cfg.symbols_path
    if not args.units:
        rc = verify_callees(
            original_exe=original_exe,
            c_root=cfg.c_root,
            work_dir=work,
            symbols_path=symbols_path,
        )
        if rc:
            raise SystemExit(rc)
    calls, unreachable, created = filler_calls(
        stage / pas_rel,
        candidates,
        read_symbols(symbols_path),
        Oracle(cfg.oracle_cache, cfg.oracle_work, delphi_image=cfg.delphi_image),
    ) if not args.units else ({}, set(candidates), {})
    keepers = record_keepers(
        {a: c for a, c in candidates.items() if a not in unreachable},
        created,
        original_exe=original_exe,
    )
    print(f"spliced: {len(spliced)} nested or code literal, {len(unreachable)} calling what no filler can name, "
          f"{len(keepers)} keeping a relocation record")
    for address in sorted(unreachable | keepers):
        _, routine = candidates.pop(address)
        spliced.append((address, routine.code, routine.relocated))
    for address, reads in data_reads(stage / pas_rel, set(candidates), excluded_units=cfg.excluded_units).items():
        calls.setdefault(address, []).extend(reads)
    for unit in sorted({u for u, _ in candidates.values()}):
        fills = {a: len(r.code) for a, (u, r) in candidates.items() if u == unit}
        unit.write_bytes(fill_unit(unit.read_bytes().decode("latin-1"), fills, calls, literals).encode("latin-1"))
    linked_c = [r for _, r in candidates.values()] + [t for a, runs in tables.items() if a in candidates for t in runs]
    for name, (count, by_dcc) in counts.items():
        filled = sum(u.stem == name for u, _ in candidates.values())
        print(f"{all_sources[name].relative_to(cfg.c_root)} ({name}.PAS): {count} routines from C, {by_dcc} linked by DCC, {filled} linked into fillers, "
              f"{count - by_dcc - filled} spliced")
    refs = json.loads(cfg.status_file.read_text())
    env = os.environ | {"UV_PROJECT_ENVIRONMENT": str(root / ".venv")}
    build_rel = cfg.build_script.relative_to(root) if cfg.build_script.is_relative_to(root) else cfg.build_script
    build_cmd = [str(build_rel) if build_rel.is_absolute() else f"./{build_rel}"]
    failed = False
    for target in args.target or list(targets):
        key, exe = targets[target]
        built = subprocess.run([*build_cmd, target], cwd=stage, env=env, capture_output=True, text=True, errors="replace", check=False)
        if built.returncode:
            raise SystemExit(f"{build_cmd[0]} {target} failed:\n{(built.stdout + built.stderr)[-3000:]}")
        if target == "main" and linked_c:
            link_into(stage / "dist" / exe, linked_c, read_symbols(symbols_path))
        if target == "main" and spliced:
            splice(stage / "dist" / exe, spliced)
        got = hashlib.sha256((stage / "dist" / exe).read_bytes()).hexdigest()
        want = refs[key]["reference_sha256"]
        print(f"{target}: {exe} {got} {'MATCH' if got == want else 'MISMATCH, want ' + want}")
        failed |= got != want
    print(f"{total} routines built from C")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
