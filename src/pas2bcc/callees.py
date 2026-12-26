"""Verify C object calls, data refs, and `case` jump tables match the original EXE's exact destinations.

Compares SPLICE objects (`<work>/*-s.obj`) against NE relocations (incl. imports), near displacements,
2-byte DS offsets (minus C displacement), and defined C ADDRESSes, requiring one target per name.

    pas2bcc-build --check
    pas2bcc-callees [--root DIR] [--original EXE] [--work DIR] [--symbols FILE]
"""

import argparse
import bisect
import re
import sys
from collections import defaultdict
from pathlib import Path

from pas2bcc.config import load_config
from pas2bcc.ne import TARGET_MASK, load_ne_image, logical_segment_bytes, read_segment_fixups
from pas2bcc.omf import LEADING, SEGMENT_TARGET, detached_tables, fixup_targets, read_omf, table_places
from pas2bcc.sources import c_sources

LOCATION_SEGMENT = 2
POINTER_PAIR = 8  # bytes after an offset fixup in which its selector fixup belongs to the same pointer
C_ADDRESS = re.compile(r"/\* ADDRESS: MAIN (0x[0-9a-fA-F]+) \*/")
FAR_CALL = 0x9A
SOURCE_SELECTOR, SOURCE_FAR_POINTER = 2, 3
NEAR_CALL, LOCATION_OFFSET, LOCATION_FAR_POINTER = 0xE8, 1, 3


def verify_callees(
    *,
    original_exe: Path,
    c_root: Path,
    work_dir: Path,
    symbols_path: Path,
) -> int:
    """Verify compiled SPLICE object relocations and jump tables against `original_exe`."""
    image = load_ne_image(original_exe)
    calls: dict[tuple[int, int], tuple[int, int, int]] = {}  # (1-based segment, call site) -> (kind, a, b)
    relocated: dict[int, set[int]] = defaultdict(set)  # 1-based segment -> fixed-up locations
    selectors: dict[tuple[int, int], int] = {}  # (1-based segment, site) -> segment a selector fixup names
    for segment in image.segment_records:
        if segment.on_disk:
            raw = logical_segment_bytes(image, segment.index - 1)
            start_rel = segment.file_offset + segment.length
            limit = min(
                (s.file_offset for s in image.segment_records if s.on_disk and s.file_offset >= start_rel),
                default=len(image.data),
            )
            for location, fixup in read_segment_fixups(image.data, segment, raw, limit=limit).items():
                relocated[segment.index].add(location)
                kind = fixup.flags & TARGET_MASK
                if fixup.source == SOURCE_SELECTOR:
                    selectors[(segment.index, location)] = fixup.target1
                if fixup.source == SOURCE_FAR_POINTER and location >= 1 and raw[location - 1] == FAR_CALL:
                    # import: (1, module, ordinal) or (2, module, name offset); internal: (0, segment, offset)
                    calls[(segment.index, location - 1)] = (kind, fixup.target1, fixup.target2)
                elif fixup.source == SOURCE_SELECTOR and location >= 3 and raw[location - 3] == FAR_CALL:
                    # an internal far call: Delphi relocates the selector; the offset is in the code
                    calls[(segment.index, location - 3)] = (kind, fixup.target1, int.from_bytes(raw[location - 2:location], "little"))
    seen: dict[str, dict[tuple[int, int, int], list[str]]] = defaultdict(lambda: defaultdict(list))
    defined: dict[str, tuple[int, int, int]] = {}
    unresolved = relocation_mismatches = table_mismatches = compared = 0
    for unit, source in c_sources(c_root).items():
        obj = work_dir / f"{unit.lower()}-s.obj"
        if not obj.is_file():
            raise SystemExit(f"{obj.name} missing: run pas2bcc-build --check first")
        addresses = [int(a, 16) for a in C_ADDRESS.findall(source.read_text(encoding="latin-1"))]
        routines = sorted(read_omf(obj, leading=True).items(), key=lambda kv: kv[1][2])
        if routines and routines[0][0] == LEADING:
            lead_off = ((addresses[0] & 0xFFFF) - len(routines[0][1][0]) - 1) & 0xFFFF
            addresses.insert(0, (addresses[0] & ~0xFFFF) | lead_off)  # never right before its routine: detached
        sites = fixup_targets(obj)
        object_starts = [start for _, (_, _, start) in routines]
        at_offset = {start: name for name, (_, _, start) in routines}  # a far call within this object
        detached = detached_tables(addresses, routines)
        places = {i: table_places(logical_segment_bytes(image, addresses[i + 1] >> 16), addresses[i + 1], routines[i + 1][1], object_starts[i + 1])
                  for i in detached}

        def original(
            index: int,
            at: int,
            *,
            _detached: dict[int, int] = detached,
            _addresses: list[int] = addresses,
            _object_starts: list[int] = object_starts,
            _places: dict[int, list[tuple[int, int, int]]] = places,
        ) -> int:
            """The original's segment offset of position at in the object's routine index."""
            if at < _detached.get(index, at + 1):
                return (_addresses[index] & 0xFFFF) + at
            at += _object_starts[index]
            return next((place + at - start for start, stop, place in _places[index] if start <= at < stop), -1)

        for number, (address, (name, (code, positions, _))) in enumerate(zip(addresses, routines, strict=True)):
            segment, offset = (address >> 16) + 1, address & 0xFFFF
            defined[name] = (0, segment, offset)
            # every relocation the original has inside this routine is a fixup in the C object
            inside = [x - offset for x in relocated[segment] if offset <= x < offset + detached.get(number, len(code))]
            compared += len(inside)
            missing = sorted(x for x in inside if x not in positions)
            # every C far call is relocated in the original: the far pointer (import) or its selector (internal)
            far = {p for p, _, location, _ in sites.get(name, ()) if location == LOCATION_FAR_POINTER}
            extra = sorted(q for q in far if q >= 1 and code[q - 1] == FAR_CALL  # not a jump table's 9A byte
                           and not {offset + q, offset + q + 2} & relocated[segment])
            if missing or extra:
                relocation_mismatches += 1
                print(f"{unit}:{name}: relocations only in the original at {missing}, C far calls without one at {extra}")
            reference = logical_segment_bytes(image, segment - 1)
            for position, callee, location, segment_relative in sites.get(name, ()):
                if callee.startswith(SEGMENT_TARGET) and location == LOCATION_SEGMENT:
                    continue  # this segment's selector
                if callee.startswith(SEGMENT_TARGET) and location != LOCATION_FAR_POINTER:
                    # a jump table's address or one of its entries: the same place in the original's routine
                    within = int.from_bytes(code[position:position + 2], "little") + int(callee.partition("+")[2] or 0)
                    owner = bisect.bisect_right(object_starts, within) - 1
                    want = original(owner, within - object_starts[owner]) if owner >= 0 else -1
                    place = original(number, position)
                    word = int.from_bytes(reference[place:place + 2], "little") if 0 <= place <= len(reference) - 2 else -1
                    if word != want:
                        table_mismatches += 1
                        print(f"{unit}:{name}: jump table word at {position} is {word:#x} in the original, {want:#x} here")
                    continue
                if callee.startswith(SEGMENT_TARGET):
                    within = int.from_bytes(code[position:position + 2], "little") + int(callee.partition("+")[2] or 0)
                    if within not in at_offset:
                        print(f"{unit}:{name}: far call at {position} into this object at {within:#x}, not a routine start")
                        relocation_mismatches += 1
                        continue
                    callee = at_offset[within]
                pair = next((q for q, c, loc, _ in sites.get(name, ()) if c == callee and loc == LOCATION_SEGMENT
                             and position < q <= position + POINTER_PAIR), None)
                if location == LOCATION_OFFSET and pair is not None:
                    # a procedure pointer: its offset here, its segment from the original's selector fixup
                    sel = selectors.get((segment, offset + pair))
                    if sel is None:
                        relocation_mismatches += 1
                        print(f"{unit}:{name}: missing selector relocation at {offset + pair:#x} for {callee}")
                        continue
                    word = int.from_bytes(reference[offset + position:offset + position + 2], "little")
                    seen[callee][(0, sel, word)].append(f"{unit}:{name}")
                    continue
                if location == LOCATION_OFFSET:
                    word = int.from_bytes(reference[offset + position:offset + position + 2], "little")
                    if not segment_relative and position >= 1 and code[position - 1] == NEAR_CALL:
                        target = (0, segment, (offset + position + 2 + word) & 0xFFFF)  # same-segment near call
                    elif segment_relative:
                        # a data offset: the C keeps the displacement (`G + 4`) in the code bytes
                        target = (3, 0, (word - int.from_bytes(code[position:position + 2], "little")) & 0xFFFF)
                    else:
                        continue
                    seen[callee][target].append(f"{unit}:{name}")
                    continue
                if position < 1 or code[position - 1] != FAR_CALL:
                    continue  # a selector or far pointer argument, not a call
                target = calls.get((segment, offset + position - 1))
                if target is None:
                    unresolved += 1  # no relocation at this call in the original EXE
                    continue
                seen[callee][target].append(f"{unit}:{name}")
    conflicts = 0
    for callee, targets in sorted(seen.items()):
        want = defined.get(callee)
        if len(targets) > 1 or (want and want not in targets):
            conflicts += 1
            print(f"{callee}:" + (f" defined at {want[1]:04X}:{want[2]:04X};" if want else ""))
            for (kind, a, b), users in sorted(targets.items()):
                print(f"    {('', 'import ', 'import name ', 'DS:')[kind]}{a:04X}:{b:04X} <- {', '.join(sorted(set(users)))}")
    names_at: dict[tuple[int, int, int], set[str]] = defaultdict(set)
    for callee, targets in seen.items():
        for target in targets:
            names_at[target].add(callee)
    aliases = {k: v for k, v in names_at.items() if len(v) > 1}
    for (kind, a, b), names in sorted(aliases.items()):
        print(f"alias {('', 'import ', 'import name ', 'DS:')[kind]}{a:04X}:{b:04X}: {', '.join(sorted(names))}")
    print(f"{len(aliases)} targets reached under more than one name")
    if not conflicts and not unresolved:  # the link step's name -> target table: kind (0 internal, 1/2 import, 3 DS offset), a, b
        symbols_path.parent.mkdir(parents=True, exist_ok=True)
        symbols_path.write_text("".join(f"{callee} {kind} {a:#x} {b:#x}\n" for callee, targets in sorted(seen.items())
                                        for kind, a, b in targets), encoding="latin-1")
    print(f"{len(seen)} callee names, {sum(len(t) for t in seen.values())} targets, "
          f"{conflicts} conflicts, {unresolved} far-call sites without a relocation")
    print(f"{relocation_mismatches} routines whose relocated sites differ from the original ({compared} original relocations compared)")
    print(f"{table_mismatches} jump table words that differ from the original")
    return 1 if conflicts or unresolved or relocation_mismatches or table_mismatches else 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--root", type=Path, help="project root directory")
    parser.add_argument("--original", type=Path, help="reference NE executable")
    parser.add_argument("--c-root", type=Path, help="directory containing C source files")
    parser.add_argument("--work", type=Path, help="directory containing compiled *-s.obj files")
    parser.add_argument("--symbols", type=Path, help="output path for symbols.txt")
    args = parser.parse_args(argv)
    cfg = load_config(args.root)
    work_dir = args.work or cfg.work_dir
    symbols_path = args.symbols or (work_dir / "symbols.txt" if args.work else cfg.symbols_path)
    return verify_callees(
        original_exe=args.original or cfg.original_exe,
        c_root=args.c_root or cfg.c_root,
        work_dir=work_dir,
        symbols_path=symbols_path,
    )


if __name__ == "__main__":
    sys.exit(main())
