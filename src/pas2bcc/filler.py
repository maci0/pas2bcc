"""Pascal/C unit rewriting, filler generation, and literal helpers for `c_build`."""

from __future__ import annotations

import re
from collections.abc import Iterable
from itertools import groupby
from pathlib import Path

from pas2bcc.config import DEFAULT_EXCLUDED_UNITS
from pas2bcc.link import Routine
from pas2bcc.loops import masked
from pas2bcc.omf import SEGMENT_TARGET
from pas2bcc.oracle import PROBE_USES, Oracle
from pas2bcc.pascal import lex, string_value
from pas2bcc.sources import C_INCLUDE, C_ROOT

ALIAS_TYPE = re.compile(r"^typedef (u?int(?:8|16)_t) (\w+);", re.M)
C_ADDRESS = re.compile(r"/\* ADDRESS: MAIN (0x[0-9a-fA-F]+) \*/")
PAS_ADDRESS = re.compile(r"\{ ADDRESS: MAIN (0x[0-9a-fA-F]+) \}")
TOP_ROUTINE = re.compile(r"\{ ADDRESS: MAIN (0x[0-9a-fA-F]+) \}\r?\n((?:procedure|function) )", re.I)
NAMED_ROUTINE = re.compile(r"\{ ADDRESS: MAIN (0x[0-9a-fA-F]+) \}\r?\n((?:procedure|function|constructor|destructor) )", re.I)

FRAME_OVERHEAD, BARE_OVERHEAD = 7, 1  # assembler entry/exit: `push bp; mov bp, sp` .. `pop bp; ret n`, or `ret`
PASCAL_BARE_OVERHEAD = 5  # a Pascal body always has a frame: `push bp; mov bp, sp` .. `leave; ret`
# a live test of a type reference keeps its VMT linked: `mov ax, offset; mov dx, seg|ds; or ax, dx; jne $+2`
CLASS_TEST_SIZE, OBJECT_TEST_SIZE = 10, 9
KEEP_LITERAL = "procedure KeepLiteral(const S: string); begin end;"  # never called: smart linking drops it
# a function's Pascal body reserves its result (`enter 2, 0`, a byte more than a bare frame) and loads it (3 bytes)
RESULT_OVERHEAD = dict.fromkeys(("boolean", "byte", "shortint", "char", "word", "integer"), 4)
FILLER_BYTE = "90h"
# shortcut: DCC's BASM rejects a longer name (Error 3) though Pascal takes it; the filler skips such a call
BASM_IDENTIFIER = 32
VMT_SUFFIX = "_VMT"  # the C name of a class reference (`extern uint8_t FAR CDECL TX_VMT[]`)
# DCC's BASM cannot call System's standard routines (FreeMem, GetMem) but can call this method, which
# DCC places in the System segment: (its symbols.txt name, its BASM name)
SYSTEM_STAND_IN = ("TOBJECT@FREE", "TObject.Free")
# System routines no other linked code calls, so DCC links them only for a Pascal caller; such a caller keeps its Pascal
SOLE_BUILTINS = {"FILESIZE", "READCHAR"}
# private VCL property setters only game code calls: BASM cannot name them, so the filler assigns the property.
# `push 0; les di, [Screen]; push es; push di; call far`
PROPERTY_SETTERS = {"TSCREEN@SETCURSOR": ("Screen.Cursor := 0;", 13)}
FAR_CALL, FAR_CALL_SIZE = 0x9A, 5
SOURCE_SELECTOR, SOURCE_FAR_POINTER = 2, 3  # NE relocation sources
NEAR_CALL, NEAR_CALL_SIZE, PUSH_CS = 0xE8, 3, 0x0E
MOV_IMMEDIATE_SIZE = 3  # mov ax, imm16
LOCATION_OFFSET, LOCATION_SEGMENT = 1, 2  # OMF fixup locations
POINTER_PAIR = 8  # bytes after an offset fixup in which its selector fixup belongs to the same pointer

INCLUDE = re.compile(r'^#include "([\w./-]+)"[^\n]*(?:\n|$)', re.M)
SIGNIFICANT = 31  # characters of a C name Borland keeps
DEFINE = re.compile(r"^#define\s+(\w+)(.*)$", re.M)
LITERAL_OFFSET = re.compile(r"\bCODE_LITERAL\((0x\w+)\)")
# the end of a routine's `#ifdef SPLICE` block; other conditionals may come before it
BLOCK_END = re.compile(r"^\}\n(?:#pragma[^\n]*\n)?#endif", re.M)
EXTERNAL = re.compile(r"^\s*(?:procedure|function)\s+(\w+)\s*(?:\([^)]*\))?\s*(?::\s*\w+)?\s*;"
                      r"\s*(?:far\s*;\s*)?external\b", re.I | re.M)
TYPED_CONSTANT = re.compile(r"^  (\w+): [^;=]*=", re.M)
ALIAS = re.compile(r"^\s*(\w+)\s*:[^;]*\babsolute\s+(?:\w+\.)?(\w+)\s*;", re.M)
DATA_READ_SIZE = 3  # mov al, moffs8


def routine_span(text: str, start: int) -> tuple[int, int, str]:
    """(header end, body end, header) of the top-level routine whose header starts at `start`."""
    depth, i = 0, start
    while i < len(text):
        ch = text[i]
        depth += ch == "("
        depth -= ch == ")"
        if ch == ";" and depth == 0:
            break
        i += 1
    else:
        raise SystemExit(f"unterminated routine header at offset {start}")
    header_end = i + 1
    end = re.compile(r"^end;[ \t]*(?:\r?\n|$)", re.I | re.M).search(text, header_end)
    if end is None:
        raise SystemExit(f"no top-level `end;` after offset {start}")
    return header_end, end.end(), text[start:header_end]


def swap_unit(text: str, addresses: list[int], link: str) -> str:
    """Replace the routines at `addresses` with `external` declarations; the link directive goes before `end.`."""
    all_addresses = sorted(int(a, 16) for a in PAS_ADDRESS.findall(text))
    if addresses != sorted(addresses) or len(set(addresses)) != len(addresses):
        raise SystemExit("C routines must be listed once each in ascending address order")
    if set(addresses) != set(all_addresses[len(all_addresses) - len(addresses):]):
        raise SystemExit("C routines are not the unit's last routines; Delphi appends linked code, "
                         "so only a suffix keeps the layout")
    covered: set[int] = set()
    newline = "\r\n" if "\r\n" in text else "\n"
    out, cursor = [], 0
    for m in TOP_ROUTINE.finditer(text):
        if int(m.group(1), 16) not in addresses:
            continue
        _, body_end, header = routine_span(text, m.start(2))
        covered |= {int(a, 16) for a in PAS_ADDRESS.findall(text, m.start(), body_end)}
        out += [text[cursor:m.start(2)], header, " external;", newline]
        cursor = body_end
    if covered != set(addresses):
        raise SystemExit(f"C must cover exactly the removed routines and their nested ones: {sorted(map(hex, covered ^ set(addresses)))}")
    out.append(text[cursor:])
    joined = "".join(out)
    ends = list(re.finditer(r"\bend\.", joined, re.I))
    if not ends:
        raise SystemExit("no final `end.` in unit")
    final = ends[-1].start()
    return joined[:final] + link + newline + joined[final:]


def is_statement(entry: str) -> bool:
    """Whether a filler entry is Pascal, not a BASM instruction."""
    return entry.endswith(";")


def fill_unit(text: str, fills: dict[int, int], calls: dict[int, list[tuple[str, int]]],
              literals: dict[int, list[str]]) -> str:
    """Replace top-level routines in `fills` with `fills[address]`-byte German-only fillers (`link.py` overwrites).

    Prepends `calls[address]` so smart linking keeps referenced targets/relocs; routines with Pascal statements
    or `literals[address]` use a Pascal body with dead `KeepLiteral` calls.
    """
    newline = "\r\n" if "\r\n" in text else "\n"
    out, cursor, done = [], 0, set()
    for m in TOP_ROUTINE.finditer(text):
        address = int(m.group(1), 16)
        if address not in fills:
            continue
        header_end, body_end, header = routine_span(text, m.start(2))
        if closed := re.compile(r"\r?\n\{\$ENDIF\}").match(text, header_end):  # the header is a conditional's last arm
            header_end = closed.end()
        name = header.split("(")[0]
        framed = "(" in header or "." in name or re.search(r":\s*string\s*;\s*$", header, re.I)
        kept = literals.get(address, [])
        entries = calls.get(address, [])
        pascal = bool(kept) or any(is_statement(entry) for entry, _ in entries)
        size = fills[address] - (FRAME_OVERHEAD if framed else PASCAL_BARE_OVERHEAD if pascal else BARE_OVERHEAD)
        returns = re.search(r":\s*(\w+)\s*;\s*$", header)
        if pascal and returns and returns[1].lower() != "string":
            if returns[1].lower() not in RESULT_OVERHEAD:
                raise SystemExit(f"{address:#x}: a Pascal filler cannot return {returns[1]}")
            size -= RESULT_OVERHEAD[returns[1].lower()]
        size -= sum(n for _, n in entries)
        if size < 0:
            raise SystemExit(f"{address:#x}: {fills[address]} bytes leave no room for an assembler filler")
        rows = [", ".join([FILLER_BYTE] * min(16, size - k)) for k in range(0, size, 16)]
        body = [*(entry for entry, _ in entries), *(f"db {row}" for row in rows)]
        if pascal:
            first = kept and not any(literals.get(a) for a in done)
            out += [text[cursor:m.start()],
                    *([f"{{$IFNDEF ENGLISH}}{KEEP_LITERAL}{{$ENDIF}}", newline, newline] if first else []),
                    text[m.start():header_end], newline, "{$IFNDEF ENGLISH}", newline, "begin", newline,
                    *(["  if False then begin", newline, *(f"    KeepLiteral({k});{newline}" for k in kept), "  end;",
                       newline] if kept else []),
                    *(f"  {line}{newline}" for outside, group in groupby(body, is_statement)
                      for line in (group if outside else ["asm", *group, "end;"])),
                    "end;", newline]
        else:
            out += [text[cursor:header_end], newline, "{$IFNDEF ENGLISH} assembler;", newline, "asm", newline,
                    *(f"  {line}{newline}" for line in body), "end;", newline]
        out += ["{$ELSE}", text[header_end:body_end], "{$ENDIF}", newline]
        cursor = body_end
        done.add(address)
    if done != set(fills):
        raise SystemExit(f"no top-level routine at {sorted(map(hex, set(fills) - done))}")
    return "".join(out) + text[cursor:]


def flatten(source: Path, seen: set[str] | None = None, *, c_root: Path = C_ROOT, c_include: Path = C_INCLUDE) -> str:
    """Inline each `#include "x.h"` from `source.parent`/`c_root`/`c_include` once for Borland C++ and `asmopt.py`."""
    seen = set() if seen is None else seen

    def inline(m: re.Match[str]) -> str:
        rel = m.group(1)
        if rel in seen:
            return ""
        seen.add(rel)
        for base in (source.parent, c_root, c_include):
            candidate = base / rel
            if candidate.is_file():
                body = flatten(candidate, seen, c_root=c_root, c_include=c_include)
                return body if not body or body.endswith("\n") else body + "\n"
        raise FileNotFoundError(f"{source}: missing #include \"{rel}\"")

    return INCLUDE.sub(inline, source.read_text(encoding="latin-1"))


def plain_types(text: str) -> str:
    """`text` with each alias of an 8- or 16-bit type (`typedef uint16_t HDC;`) expanded to that base type."""
    aliases = {m[2]: m[1] for m in ALIAS_TYPE.finditer(text)}
    if not aliases:
        return text
    stripped = ALIAS_TYPE.sub("", text)
    blank = masked(stripped)
    pattern = re.compile(rf"\b(?:{'|'.join(map(re.escape, aliases))})\b")
    out, at = [], 0
    for m in pattern.finditer(blank):
        out += [stripped[at:m.start()], aliases[m[0]]]
        at = m.end()
    return "".join(out) + stripped[at:]


def target_of(routine: Routine, position: int, name: str,
              symbols: dict[str, tuple[int, int, int]]) -> tuple[int | None, int, int]:
    """`(kind, segment, offset)` of a fixup via `symbols` or the routine's object-local map; `(None, 0, 0)` if unknown."""
    if name.startswith(SEGMENT_TARGET):
        word = int.from_bytes(routine.code[position:position + 2], "little") + int(name.partition("+")[2] or 0)
        return (0, *routine.local[word]) if word in routine.local else (None, 0, 0)
    return symbols.get(name, (None, 0, 0))


def type_of_vmt(name: str, game_types: dict[str, tuple[str, str]]) -> tuple[str, str] | None:
    """The game type a C name `T_VMT` refers to, handling Borland's 31-character identifier limit."""
    if not name.upper().endswith(VMT_SUFFIX):
        cut = name.lstrip("_")
        if len(cut) == SIGNIFICANT and re.sub(r"_V?M?$", "", cut, flags=re.I).lower() in game_types:
            raise SystemExit(f"{cut}..._VMT: longer than {SIGNIFICANT} characters")
        return None
    key = name.lstrip("_")[:-len(VMT_SUFFIX)].lower()
    native = "tnative" + key[1:]
    if (known := game_types.get(native) or game_types.get(key)) is not None:
        return known
    longer = [value for full, value in game_types.items() if full.startswith(native)]
    return longer[0] if len(longer) == 1 else None


def filler_calls(units: Path, candidates: dict[int, tuple[Path, Routine]],
                 symbols: dict[str, tuple[int, int, int]], oracle: Oracle
                 ) -> tuple[dict[int, list[tuple[str, int]]], set[int], dict[int, set[tuple]]]:
    """Compute what each filler candidate must reference so smart linking keeps needed symbols and relocations."""
    shorten_long_names(units)
    library_units = {u.lower() for u in PROBE_USES}  # the tree vendors some (GRAPHICS.PAS): their code keeps their VMTs
    game_types = {m.group(1).lower(): (f"{unit.stem}.{m.group(1)}", m.group(2).lower())
                  for unit in [*units.glob("*.INC"), *units.glob("*.PAS")] if unit.stem.lower() not in library_units
                  for m in re.finditer(r"^\s*(\w+)\s*=\s*(class|object)\b", unit.read_bytes().decode("latin-1"),
                                       re.I | re.M)}
    names: dict[tuple[int, int], str] = {}
    home: dict[tuple[int, int], str] = {}  # (segment, offset) -> lowercased game unit declaring the routine
    for unit in units.glob("*.PAS"):
        text = unit.read_bytes().decode("latin-1")
        impl = re.search(r"^implementation\b", text, re.I | re.M)
        interface = text[:impl.start()].lower() if impl is not None else ""
        for m in NAMED_ROUTINE.finditer(text):  # a filler may call a constructor or destructor too
            a = int(m.group(1), 16)
            name_match = re.match(r"[\w.]+", text[m.end():])
            if name_match is None:
                continue
            name = name_match.group(0)
            if "." in name or re.search(rf"\b(procedure|function)\s+{name.lower()}\b", interface):
                home[((a >> 16) + 1, a & 0xFFFF)] = unit.stem.lower()
            else:  # implementation-only: visible in its own unit alone
                home[((a >> 16) + 1, a & 0xFFFF)] = f"{unit.stem.lower()}!"
            names[((a >> 16) + 1, a & 0xFFFF)] = name if "." in name else f"{unit.stem}.{name}"  # as DATEN writes SCHIRM.X
    callable_names = {k: v for k, v in names.items() if len(v.rpartition(".")[2]) <= BASM_IDENTIFIER}
    library = {name: (kind, a, b) for name, (kind, a, b) in symbols.items()
               if kind in (1, 2) or kind == 0 and (a, b) not in names}
    spelled = {name: name.replace("@", ".") for name in library}
    used = {path: used_units(path) for path, _ in candidates.values()}
    probe_units: dict[str, str] = {u.lower(): u for u in PROBE_USES}
    scopes = {path: tuple(probe_units[u] for u in ulist if u in probe_units) for path, ulist in used.items()}
    constructors = {name: name.split("@")[0] + ".Create" for name, (kind, _, _) in library.items()
                    if kind == 0 and "@" in name}
    oracle.ask([("basm", p, scope) for scope in set(scopes.values())
                for p in [*spelled.values(), *set(constructors.values())]])
    system = symbols[SYSTEM_STAND_IN[0]][1] if SYSTEM_STAND_IN[0] in symbols else None
    per_scope: dict[tuple[str, ...], tuple[dict, dict, dict]] = {}
    for scope in set(scopes.values()):
        ok = {name for name in library
              if isinstance(ans := oracle.get(("basm", spelled[name], scope)), str)
              and ans.split(":")[0] == str(library[name][0])}
        reach = dict(callable_names)
        for name in ok:
            kind, a, b = library[name]
            if kind == 0:
                reach.setdefault((a, b), spelled[name])
        imp = {library[name]: spelled[name] for name in ok if library[name][0] in (1, 2)}
        extra = {library[name][1]: create for name, create in sorted(constructors.items())
                 if isinstance(ans := oracle.get(("basm", create, scope)), str) and ans.startswith("0:")}
        per_scope[scope] = (reach, imp, extra)
    pushes: dict[tuple[int, int], list[bool]] = {}
    for _, routine in candidates.values():
        for position, name, _, _ in routine.fixups:
            kind, segment, offset = target_of(routine, position, name, symbols)
            if kind == 0 and position >= 1 and routine.code[position - 1] == NEAR_CALL:
                pushes.setdefault((segment, offset), []).append(position >= 2 and routine.code[position - 2] == PUSH_CS)
    far_callee = {k for k, v in pushes.items() if all(v)}
    out: dict[int, list[tuple[str, int]]] = {}
    unreachable: set[int] = set()
    created: dict[int, set[tuple]] = {}

    def visible_callable(path: Path) -> dict[tuple[int, int], str]:
        visible = set(used[path]) | {path.stem.lower()}
        return {k: v for k, v in per_scope[scopes[path]][0].items()
                if home.get(k, path.stem.lower()).rstrip("!") == path.stem.lower() or home.get(k) in visible}

    named = {t[1:] for path, r in candidates.values() for k in [visible_callable(path)]
             for q, n, _, _ in r.fixups if (t := target_of(r, q, n, symbols))[0] == 0 and t[1:] in k}
    for address, (path, routine) in candidates.items():
        _, imports, extra = per_scope[scopes[path]]
        callable_here = visible_callable(path)
        imports = {**imports, **own_imports(path, symbols)}
        stand_in = {system: SYSTEM_STAND_IN[1]} if system is not None else {}
        for (segment, _), name in sorted(callable_here.items()):
            stand_in.setdefault(segment, name)
        for segment, name in extra.items():
            stand_in.setdefault(segment, name)
        refs: list[tuple[str, int]] = []
        keys: set[tuple] = set()
        reached: set[int] = set()
        selectors = {p for p, _, location, _ in routine.fixups if location == LOCATION_SEGMENT}
        for position, name, location, segment_relative in routine.fixups:
            kind, segment, offset = target_of(routine, position, name, symbols)
            code = routine.code[position - 1] if position >= 1 else -1
            if name in SOLE_BUILTINS or kind == 0 and code in (NEAR_CALL, FAR_CALL) and (segment, offset) in names \
                    and (segment, offset) not in callable_here and (segment, offset) not in named:
                unreachable.add(address)
                break
            if name in PROPERTY_SETTERS:
                if PROPERTY_SETTERS[name] not in refs:
                    refs.append(PROPERTY_SETTERS[name])
                reached.add(segment)
                keys.add((SOURCE_SELECTOR, 0, segment, 0))
                continue
            if (vmt_type := type_of_vmt(name, game_types)) is not None:
                spelled_type, kind_word = vmt_type
                test = (f"if Pointer({spelled_type}) = nil then;", CLASS_TEST_SIZE) if kind_word == "class" \
                    else (f"if TypeOf({spelled_type}) = nil then;", OBJECT_TEST_SIZE)
                if test not in refs:
                    refs.append(test)
                continue
            if kind == 0 and location == LOCATION_OFFSET and segment_relative and (segment, offset) in callable_here:
                paired = any(position < q <= position + POINTER_PAIR for q in selectors)
                refs.append((f"mov ax, {'seg' if paired else 'offset'} {callable_here[(segment, offset)]}", MOV_IMMEDIATE_SIZE))
                if paired:
                    keys.add((SOURCE_SELECTOR, 0, segment, 0))
            elif kind == 0 and code == NEAR_CALL and (segment, offset) in callable_here:
                far = (segment, offset) in far_callee
                refs.append((f"call {callable_here[(segment, offset)]}", NEAR_CALL_SIZE + far))
            elif kind in (1, 2) and code == FAR_CALL:
                if (kind, segment, offset) not in imports:
                    continue
                refs.append((f"call {imports[(kind, segment, offset)]}", FAR_CALL_SIZE))
                keys.add((SOURCE_FAR_POINTER, kind, segment, offset))
            elif kind == 0 and code == FAR_CALL:
                if (segment, offset) in callable_here:
                    refs.append((f"call {callable_here[(segment, offset)]}", FAR_CALL_SIZE))
                elif segment != routine.segment and segment not in reached:
                    if segment not in stand_in:
                        continue
                    refs.append((f"call {stand_in[segment]}", FAR_CALL_SIZE))
                else:
                    continue
                reached.add(segment)
                keys.add((SOURCE_SELECTOR, 0, segment, 0))
        else:
            if refs:
                out[address] = refs
            created.setdefault(routine.segment, set()).update(keys)
    return out, unreachable, created


def shorten_long_names(units: Path) -> None:
    """Rename plain routines exceeding `BASM_IDENTIFIER` characters in staged Pascal sources."""
    files = [*units.glob("*.PAS"), *units.glob("*.DPR"), *units.glob("*.INC")]
    texts: dict[Path, str] = {}
    for f in files:
        raw = f.read_bytes()
        if f.suffix.upper() == ".INC" and (b"\x00" in raw or raw[:1] == b"\x80"):
            continue  # skip staged binary OMF object .INC files
        texts[f] = raw.decode("latin-1")
    long = sorted({m.group(1) for t in texts.values()
                   for m in re.finditer(r"^(?:procedure|function)\s+(\w+)\b(?!\.)", t, re.I | re.M)
                   if len(m.group(1)) > BASM_IDENTIFIER}, key=str.lower)
    if not long:
        return
    alias = {n.lower(): f"{n[:BASM_IDENTIFIER - 4]}_{i:03d}" for i, n in enumerate(long)}
    word = re.compile(r"\b(" + "|".join(map(re.escape, long)) + r")\b", re.I)
    for f, t in texts.items():
        new = word.sub(lambda m: alias[m.group(1).lower()], t)
        if new != t:
            f.write_bytes(new.encode("latin-1"))


def code_literals(text: str, address: int, gap: int | None) -> list[str] | None:
    """Pascal spellings of string literals placed before the routine at `address`, or None if no reading fits `gap`."""
    m = next(m for m in TOP_ROUTINE.finditer(text) if int(m.group(1), 16) == address)
    header_end, body_end, _ = routine_span(text, m.start(2))
    seen: dict[str, str] = {}
    tokens = lex(text[header_end:body_end])
    constants: dict[str, str] = {}
    for k, token in enumerate(tokens):
        if token.kind == "string" and k > 1 and tokens[k - 1].text == "=" and tokens[k - 2].kind == "name" \
                and tokens[k + 1].text == ";" and tokens[k - 3].text.lower() in ("const", ";"):
            constants[tokens[k - 2].text.lower()] = token.text
            continue
        spelled = token.text if token.kind == "string" else constants.get(token.text.lower()) if token.kind == "name" else None
        if spelled is not None:
            seen.setdefault(string_value(spelled), spelled)
    for dropped in ((), (1,), (0,), (0, 1)):
        keep = {v: t for v, t in seen.items() if len(v) not in dropped}
        if keep and (gap is None or sum(len(v.encode("latin-1")) + 1 for v in keep) == gap):
            return list(keep.values())
    return None


def table_literal(size: int, number: int = 0) -> str:
    """Pascal spelling of a string literal occupying `size` bytes, reserving room for jump tables."""
    text = chr(ord("T") + number) * (size - 1)
    if not 1 < len(text) < 256:
        raise SystemExit(f"a jump table of {size} bytes does not fit one string literal")
    return "+\r\n      ".join(f"'{text[k:k + 64]}'" for k in range(0, len(text), 64))


def literal_size(spelled: str) -> int:
    """Bytes DCC stores for a string literal, including its length byte."""
    return 1 + sum(len(string_value(t.text).encode("latin-1")) for t in lex(spelled) if t.kind == "string")


def with_table(literals: list[str], table: str, before: int) -> list[str]:
    """Insert `table` into `literals` so it ends `before` bytes ahead of the routine entry."""
    for k in range(len(literals) + 1):
        if literal_size(table) + sum(map(literal_size, literals[k:])) == before:
            return [*literals[:k], table, *literals[k:]]
    raise SystemExit(f"no string literal ends {before} bytes before the entry, where the jump tables start")


def check_literals(segment: bytes, address: int, literals: list[str], tables: list[str]) -> None:
    """Verify `segment` holds the same string literals in order before `address`."""
    at = address & 0xFFFF
    for spelled in reversed(literals):
        at -= literal_size(spelled)
        if at < 0:
            raise SystemExit(f"{address:#x}: string literal {spelled} underflows segment start")
        if spelled in tables:
            continue
        text = string_value(spelled).encode("latin-1")
        if segment[at:at + len(text) + 1] != bytes([len(text)]) + text:
            raise SystemExit(f"{address:#x}: the original has another literal than {spelled} at {at:#x}")


def literal_macros(c_text: str) -> re.Pattern[str]:
    """Return a regex matching `CODE_LITERAL` or any macro expanding to it."""
    names = {"CODE_LITERAL"}
    c_text = c_text.replace("\\\n", " ")
    while True:
        more = {m.group(1) for m in DEFINE.finditer(c_text)
                if any(re.search(rf"\b{n}\b", m.group(2)) for n in names)} - names
        if not more:
            return re.compile(r"\b(" + "|".join(sorted(names)) + r")\b")
        names |= more


def own_imports(path: Path, symbols: dict[str, tuple[int, int, int]]) -> dict[tuple[int, int, int], str]:
    """Imports declared `external` in `path`, keyed as `symbols.txt` keys them."""
    found = {}
    for m in EXTERNAL.finditer(path.read_bytes().decode("latin-1")):
        target = symbols.get(m.group(1).upper())
        if target and target[0] in (1, 2):
            found[target] = m.group(1)
    return found


def used_units(path: Path) -> list[str]:
    """Lowercased unit names in `path`'s German-build `uses` clauses, in declaration order."""
    names, inside = [], False
    for token in lex(path.read_bytes().decode("latin-1")):
        if token.kind == "keyword" and token.text.lower() == "uses":
            inside = True
        elif inside and token.text == ";":
            inside = False
        elif inside and token.kind == "name":
            names.append(token.text.lower())
    return list(dict.fromkeys(names))


def data_reads(units: Path, fills: set[int], excluded_units: Iterable[str] = DEFAULT_EXCLUDED_UNITS) -> dict[int, list[tuple[str, int]]]:
    """Map routine addresses to BASM reads keeping typed constants only filled routines reference."""
    excluded = {u.upper() for u in excluded_units}
    kept: list[str] = []
    filled: dict[str, dict[int, str]] = {}
    for unit in units.glob("*.PAS"):
        if unit.stem.upper() in excluded:
            continue
        text, cursor = unit.read_bytes().decode("latin-1"), 0
        for m in TOP_ROUTINE.finditer(text):
            if (address := int(m.group(1), 16)) in fills:
                _, end, _ = routine_span(text, m.start(2))
                kept.append(text[cursor:m.start()])
                filled.setdefault(unit.stem.upper(), {})[address] = text[m.start():end]
                cursor = end
        kept.append(text[cursor:])
    left = {w.upper() for text in kept for w in re.findall(r"\w+", ALIAS.sub("", re.sub(r"\{[^$][^}]*\}", "", text)))}
    out: dict[int, list[tuple[str, int]]] = {}
    for include in units.glob("*.INC"):
        text = include.read_bytes().decode("latin-1")
        for constant in TYPED_CONSTANT.findall(text):
            names = {constant.upper()} | {a.upper() for a, base in ALIAS.findall(text) if base.upper() == constant.upper()}
            if names & left:
                continue
            own = include.stem.upper()
            reader = next((a for unit in sorted(filled, key=lambda u: (u != own, u)) for a, body in sorted(filled[unit].items())
                           if names & {w.upper() for w in re.findall(r"\w+", body)}), None)
            if reader is not None:
                name = min((n for n in [constant, *(a for a, base in ALIAS.findall(text) if base.upper() == constant.upper())]
                            if len(n) <= BASM_IDENTIFIER), key=lambda n: n != constant, default=None)
                if name is None:
                    raise SystemExit(f"{include.name}: {constant} is too long for BASM and has no shorter alias")
                read = f"mov al, byte ptr {name}", DATA_READ_SIZE
                if read not in out.setdefault(reader, []):
                    out[reader].append(read)
    return out
