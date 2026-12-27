"""Rewrite Borland C++ 3.1 `-S` assembly toward Delphi 1 code shape.

    asmopt.py IN.ASM OUT.ASM SOURCE.C [--splice]

`--splice` rewrites intra-file near calls to `SPLICE_<name>` fixups for EXE patching.

C-comment directives (before definition or `extern`):
- `/* FRAME n */`: force `enter` size to `n` (unused locals / unspilled `with` pointers).
- `/* STRING RESULT */`: Delphi `string` function; hidden first result ptr pushed/popped by caller (callee pops 4 fewer bytes; post-call ptr stays on stack).
- `/* ADD NEGATIVE n */`: keep `add r,-n` (`X + (-n)` vs `sub r,n`).
- `/* ADD n SUBTRACT k */`: split `add r, n-k` into `add r, n; sub r, k`.
- `/* REF ARGS */` / `/* REF ARGS 1 3 */`: treat all or 1-based far-pointer params as refs (`les di, P; push es; push di`); `/* VALUE ARGS */`: plain pointers.
- `/* ARM CALLS */`: `uncross` splits cross-jumped tails after each arm's call.
- `/* IF CHAIN */`: disable `case_register`. `/* TYPECASTS */`: keep every far-pointer load (`reload_pass`).
- `/* NEGATED COMPARE */`: LongInt `>=` keeps `<` branch order (`long_compare_order`).
- `/* WITH CALL */`: keep `with F()^` DX:AX pointer in ES:DI (`with_field_pointer`).
- `/* FILE STAYS */`: keep file pointer argument layout.
- `Byte S[256]; StrParam(S, Arg);`: inline value-`string` param copy. `Type__Method` -> `TYPE@METHOD`.

`SOURCE.C` return types drive register liveness at `ret` (`void`: none; byte: AL; word: AX; else AX+DX). Runs
before `wasm` so length changes re-lay jumps/fixups; passes check register, alias, and flag liveness safety
across four groups: reload/pointer passes, LongInt/Word/Double arithmetic & stores, control-flow/loops/parts
(built with `-O-`), and indexing/enclosing-frame/idiom rewrites (requires `-r-` for BX->DI).
"""

from __future__ import annotations

import argparse
import functools
import itertools
import re
import sys
from collections.abc import Iterable
from pathlib import Path
from typing import TypeGuard, TypeVar


if __name__ == "__main__" and __package__ is None:
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
    sys.modules.setdefault("pas2bcc.asmopt", sys.modules[__name__])

LABEL = re.compile(r"^([@\w]+):\s*$")

INSTR = re.compile(r"^\t(\w+)\t?(.*)$")

BYTE_PARTS = {"ax": {"ax", "al", "ah"}, "bx": {"bx", "bl", "bh"}, "cx": {"cx", "cl", "ch"},
              "dx": {"dx", "dl", "dh"}, "si": {"si"}, "di": {"di"}}

WORD_REGS = ("ax", "bx", "cx", "dx", "si", "di")

IMPLICIT = {"cwd", "cbw", "mul", "div", "idiv", "imul", "xchg", "lods", "stos", "movs", "rep",
            "repe", "repne", "repz", "repnz", "scas", "scasb", "scasw", "cmps", "cmpsb", "cmpsw",
            "int", "in", "out", "lodsb", "stosb", "movsb", "lodsw", "stosw", "movsw",
            "pusha", "popa", "sahf", "lahf"}

_REG_CALL_READS: dict[str, set[str]] = {
    "F_LXMUL@": {"al", "ah", "dl", "dh", "bl", "bh", "cl", "ch"},
    "N_LXMUL@": {"al", "ah", "dl", "dh", "bl", "bh", "cl", "ch"},
    "F_LXLSH@": {"al", "ah", "dl", "dh", "cl"},
    "N_LXLSH@": {"al", "ah", "dl", "dh", "cl"},
    "F_LXRSH@": {"al", "ah", "dl", "dh", "cl"},
    "N_LXRSH@": {"al", "ah", "dl", "dh", "cl"},
    "F_LXURSH@": {"al", "ah", "dl", "dh", "cl"},
    "N_LXURSH@": {"al", "ah", "dl", "dh", "cl"},
    "OBJECTINIT": {"di"},
    "OBJECTDONE": {"di"},
    "SYSSETMASK": {"al", "ah", "dl", "dh"},
}

STATEMENT_LABELS: set[str] = set()  # Borland labels followed by a C source line: a real join, not a cross-jump

UNCROSS_LABELS = itertools.count()  # labels must be unique across the whole .asm file

IDENT = 32  # Borland C++ keeps 32 significant characters of an identifier

# src/c spells types the C way; this module's tables key on the Delphi-shaped names
CANONICAL_TYPES = {"uint8_t": "Byte", "int8_t": "ShortInt", "uint16_t": "Word", "int16_t": "int",
                   "uint32_t": "unsigned long", "int32_t": "long"}

C_TYPE_WORDS = {"void", "char", "short", "int", "long", "unsigned", "signed"}

QUOTED = re.compile(r"/\*.*?\*/|//[^\n]*|'(?:\\.|[^'\\])*'|\"(?:\\.|[^\"\\])*\"", re.S)

def struct_typedefs(text: str) -> list[str]:
    """The names `typedef struct [TAG] { ... } NAME;` declares (braces nest)."""
    names = []
    for m in re.finditer(r"\btypedef\s+struct\b[^{;]*\{", text):
        depth, i = 1, m.end()
        while depth and i < len(text):
            depth += {"{": 1, "}": -1}.get(text[i], 0)
            i += 1
        name = re.match(r"\s*(\w+)", text[i:])
        if name:
            names.append(name.group(1))
    return names

def canonical(source: str) -> str:
    """Normalize C declarations for pattern matching: expand `-ml -p` implicit `far pascal`/`far *` and fixed-width types. Preserves comments/literals; idempotent."""
    kept: list[str] = []
    def hide(m: re.Match[str]) -> str:
        kept.append(m.group(0))
        return f"\0{len(kept) - 1}\0"
    text = QUOTED.sub(hide, source)
    text = re.sub(r"\b(" + "|".join(CANONICAL_TYPES) + r")\b", lambda m: CANONICAL_TYPES[m.group(1)], text)
    text = re.sub(r"\b(NEAR|FAR|CDECL)\b", lambda m: m.group(1).lower(), text)  # src/c/include/platform.h
    # under -p a near routine or near data is pascal: `near X` -> `near pascal X` (a `near *` pointer stays)
    text = re.sub(r"\bnear\b(?!\s*\*)(?!\s+(?:pascal|cdecl)\b)", "near pascal", text)
    types = C_TYPE_WORDS | set(re.findall(r"\btypedef\b[^;{]*?\b(\w+)\s*(?:\[[^\]]*\]\s*)*;", text)) \
        | set(struct_typedefs(text)) | {"Byte", "Word", "ShortInt", "TObject"}
    text = re.sub(r"\b(" + "|".join(sorted(types)) + r")(\s*)\*", lambda m: f"{m.group(1)} far *", text)
    text = re.sub(r"\b(struct\s+\w+)(\s*)\*", r"\1 far *", text)  # `struct TAG *`
    while re.search(r"far \*\s*\*", text):  # every level of a pointer to pointer is far too
        text = re.sub(r"far \*\s*\*", "far * far *", text)
    def declarator(m: re.Match[str]) -> str:
        head, name = m.group(1), m.group(2)
        if re.search(r"\b(?:pascal|cdecl|interrupt)\b", head) or name in types:
            return m.group(0)
        if re.search(r"\b(?:near|far)\s*$", head):
            return f"{head.rstrip()} pascal {name}("
        return f"{head.rstrip()} far pascal {name}("
    # a definition or prototype: `[extern] TYPE NAME(` at the start of a line
    text = re.sub(r"^(?!(?:return|else|case|goto|do|if|while|for|switch|typedef|sizeof)\b)((?:\0\d+\0\s*)*(?:extern\s+)?(?:const\s+|volatile\s+|unsigned\s+|signed\s+|struct\s+)*\w+[\w\s*]*?[\s*])(\w+)\s*\(",
                  declarator, text, flags=re.M)
    # `typedef R (*NAME)(...)`: the convention goes inside the parentheses
    text = re.sub(r"(\btypedef\b[^;(]*\()\s*((?:far\s+|near\s+)?)(?!pascal\b|cdecl\b|far\s+pascal\b|near\s+pascal\b)\*",
                  lambda m: f"{m.group(1)}{m.group(2) or 'far '}pascal *", text)
    return re.sub(r"\0(\d+)\0", lambda m: kept[int(m.group(1))], text)

LONG_REGS = ("ax", "dx")

def split_ops(text: str) -> list[str]:
    depth, cut = 0, None
    for i, ch in enumerate(text):
        depth += ch == "["
        depth -= ch == "]"
        if ch == "," and depth == 0:
            cut = i
            break
    return [text.strip()] if cut is None else [text[:cut].strip(), text[cut + 1:].strip()]

LONG_REMAINDER = ("\tdb\t89h,0C8h", "\tdb\t89h,0DAh")  # mov ax,cx; mov dx,bx in Delphi's encoding

DB_ADD_DI = re.compile(r"\s*db\s+81h,0C7h,(\d+),(\d+)\s*$")

@functools.lru_cache(maxsize=None)
def parsed(line: str) -> tuple[str, tuple[str, ...]] | None:
    d = DB_ADD_DI.match(line)
    if d:  # Delphi's `add di, imm16` emitted as bytes; analysis must still see DI change
        return ("add", ("di", str(int(d.group(1)) | int(d.group(2)) << 8)))
    if re.match(r"\s*db\s+89h,0C7h\s*$", line):
        return ("mov", ("di", "ax"))
    if line in LONG_REMAINDER:
        return ("mov", ("ax", "cx") if line == LONG_REMAINDER[0] else ("dx", "bx"))
    m = INSTR.match(line)
    return (m.group(1), tuple(split_ops(m.group(2))) if m.group(2).strip() else ()) if m else None

Instr = tuple[str, list[str]]

_T = TypeVar("_T")

def parse(line: str) -> Instr | None:
    q = parsed(line)  # rules read the same lines many times
    return (q[0], list(q[1])) if q else None

def _must_parse(line: str) -> Instr:
    q = parse(line)
    assert q is not None, f"expected instruction: {line!r}"
    return q

def _parse_all(lines: Iterable[str]) -> list[Instr] | None:
    out: list[Instr] = []
    for line in lines:
        q = parsed(line)
        if q is None:
            return None
        out.append((q[0], [*q[1]]))
    return out

def _all_some(items: list[_T | None]) -> TypeGuard[list[_T]]:
    return all(items)

def regs_in(text: str) -> set[str]:
    words = set(re.findall(r"\b[a-z]{2}\b", text))
    return {r for r, parts in BYTE_PARTS.items() if parts & words} | ({"es"} & words)

def split_disp(op: str) -> tuple[str, int] | None:
    """`word ptr es:[bx+11]` -> ("es:[bx]", 11); `word ptr DGROUP:_X+2` -> ("DGROUP:_X", 2)."""
    op = re.sub(r"^(byte|word|dword) ptr ", "", op)
    m = re.fullmatch(r"(.*?)\[(\w+)([+-]\d+)?\]", op)
    if m:
        return f"{m.group(1)}[{m.group(2)}]", int(m.group(3) or 0)
    m = re.fullmatch(r"([A-Za-z_@:][\w:@]*)([+-]\d+)?", op)
    if m and not re.fullmatch(r"[a-z]{2}", m.group(1)):
        return m.group(1), int(m.group(2) or 0)
    return None

def is_mem(op: str) -> bool:
    return "[" in op or "ptr" in op or ":" in op

def label_index(lines: list[str], name: str) -> int | None:
    for i, line in enumerate(lines):
        m = LABEL.match(line)
        if m and m.group(1) == name:
            return i
    return None

HALVES = {"ax": {"al", "ah"}, "bx": {"bl", "bh"}, "cx": {"cl", "ch"}, "dx": {"dl", "dh"}}

# Halves live at `ret`, by C return type; anything else counts as AX and DX.
RESULT_HALVES = {"void": set(), "Byte": {"al"}, "ShortInt": {"al"}, "char": {"al"},
                 "Word": {"al", "ah"}, "int": {"al", "ah"}, "short": {"al", "ah"}, "unsigned": {"al", "ah"}}

ALL_RESULT = {"al", "ah", "dl", "dh"}

def halves_in(text: str) -> set[str]:
    """Registers named in text, 16-bit general registers split into byte halves."""
    out: set[str] = set()
    for word in re.findall(r"\b[a-z]{2}\b", text):
        if word in HALVES:
            out |= HALVES[word]
        elif any(word in v for v in HALVES.values()) or word in ("si", "di", "es"):
            out.add(word)
    return out

def dead(lines: list[str], start: int, regs: set[str]) -> bool:
    """True when every path from `start` overwrites each of regs before reading it."""
    paths: list[tuple[int, set[str]]] = [(start, halves_in(" ".join(regs)))]
    walked: dict[int, set[str]] = {}  # line -> registers some path already carried past it
    while paths:
        i, live = paths.pop()
        if not _path_dead(lines, i, live, paths, walked):
            return False
    return True

def _path_dead(lines: list[str], i: int, live: set[str], paths: list[tuple[int, set[str]]], walked: dict[int, set[str]]) -> bool:
    """dead() along the fall-through path from line i; jump targets are appended to paths."""
    while live and i < len(lines):
        if live <= walked.get(i, set()):
            return True
        walked[i] = walked.get(i, set()) | live
        p = parse(lines[i])
        if p is None:
            i += 1
            continue
        mnem, ops = p
        if mnem == "call":
            if ops and (halves_in(ops[0]) & live):
                return False
            callee = ops[0].split()[-1].upper()[:IDENT] if ops else ""
            if live & _REG_CALL_READS.get(callee, set()):
                return False
            return True  # standard pascal/cdecl calls pass arguments on the stack
        if mnem in ("ret", "retf"):
            return not live & RESULT
        if mnem == "cbw":  # reads AL, writes AH
            if "al" in live:
                return False
            live -= {"ah"}
            i += 1
            continue
        if mnem in ("cwd", "div", "idiv"):  # cwd: AX -> DX; div: DX:AX and the operand -> AX, DX
            reads = {"al", "ah"} | (set() if mnem == "cwd" else {"dl", "dh"} | halves_in(ops[0]))
            if live & reads:
                return False
            live -= {"dl", "dh"} | (set() if mnem == "cwd" else {"al", "ah"})
            i += 1
            continue
        if mnem in ("mul", "imul") and len(ops) == 1:  # AX and the operand -> DX:AX, or a byte operand and AL -> AX
            word = "byte ptr" not in ops[0] and ops[0] not in ("al", "ah", "bl", "bh", "cl", "ch", "dl", "dh")
            if live & ({"al"} | ({"ah"} if word else set()) | halves_in(ops[0])):
                return False
            live -= {"al", "ah"} | ({"dl", "dh"} if word else set())
            i += 1
            continue
        if mnem == "xchg" and all(o in WORD_REGS for o in ops):  # each register's fate becomes the other's
            a_set, b_set = halves_in(ops[0]), halves_in(ops[1])
            if len(a_set) == len(b_set):
                a, b = sorted(a_set), sorted(b_set)
                swap = {**dict(zip(a, b)), **dict(zip(b, a))}
                live = {swap.get(r, r) for r in live}
            else:
                new_live = set(live) - a_set - b_set
                if live & a_set:
                    new_live |= b_set
                if live & b_set:
                    new_live |= a_set
                live = new_live
            i += 1
            continue
        if mnem == "db":
            if ops == ["1Bh", "0D3h"]:  # sbb dx,bx
                if live & {"dl", "dh", "bl", "bh"}:
                    return False
                i += 1
                continue
            if ops[:2] == ["81h", "0E2h"]:  # and dx,0
                if live & {"dl", "dh"}:
                    return False
                i += 1
                continue
            return False
        if mnem in IMPLICIT and not (mnem == "imul" and len(ops) == 2 and "," in ops[1]):  # `imul r, m, k` writes only r
            return False
        if mnem == "jmp" and (m := re.match(r"word ptr cs:.*\[(bx|di)\]", ops[0])) and not halves_in(m[1]) & live:  # a jump table: any later label
            paths += [(k, set(live)) for k in range(i + 1, len(lines)) if LABEL.match(lines[k])]
            return True
        if mnem == "jmp":
            target = label_index(lines, ops[0].split()[-1])
            if target is None:
                return False
            i = target
            continue
        if mnem.startswith("j") or mnem.startswith("loop"):
            if (mnem == "jcxz" or mnem.startswith("loop")) and (live & {"cl", "ch"}):
                return False
            target = label_index(lines, ops[0].split()[-1])
            if target is None:
                return False
            paths.append((target, set(live)))
            i += 1
            continue
        if mnem == "mov" and ops[0] == "al" and i + 1 < len(lines) and parse(lines[i + 1]) == ("push", ["ax"]) \
                and not (halves_in(ops[1]) & live):
            live -= {"al", "ah"}  # a byte argument: the callee ignores the AH it pushes
            i += 2
            continue
        reads = set().union(*(halves_in(o) for o in ops[1:])) if len(ops) > 1 else set()
        dest = ops[0] if ops else ""
        pure_write = mnem in ("mov", "les", "lds", "lea", "pop") and not is_mem(dest) or mnem == "imul" and len(ops) == 2 and "," in ops[1] \
            or mnem in ("xor", "sub") and len(ops) == 2 and ops[0] == ops[1] and not is_mem(dest)  # zeroing idiom
        if pure_write and mnem in ("xor", "sub"):
            reads = set()
        if not pure_write:
            reads |= halves_in(dest)
        if reads & live:
            return False
        if pure_write:
            live -= halves_in(dest) | ({"es"} if mnem == "les" else {"ds"} if mnem == "lds" else set())
        i += 1
    return not live

SPLIT_ADD: tuple[int, int] | None = None  # `/* ADD n SUBTRACT k */`: Borland folds `+ n - k` on a LongInt, Delphi does not

KEPT_ADDS: set[str] = set()  # `/* ADD NEGATIVE n */` on the routine being rewritten: `add r,-n` stays

FIELD_SIZES = {"Byte": 1, "ShortInt": 1, "char": 1, "Word": 2, "int": 2, "long": 4, "TObject": 4, "TPoint": 4, "TSearchRec": 44, "TFile": 128, "TText": 256}

POINTERS: set[int] = set()

VAR_SLOTS: set[int] = set()  # the frame offsets of the routine's own `/* REF ARGS */`: its `var` parameters, always an address

ENCLOSED_CALLEES: set[str] = set()  # nested routines, whose last parameter is `Enclosing`

CALLEE_PUSHES: dict[str, list[str]] = {}  # NAME -> its argument pushes in order: "P"/"p" far pointer halves

FAR_GLOBALS: set[str] = set()  # globals declared `T far * near pascal NAME`, upper case

FAR_ARRAYS: set[str] = set()  # arrays declared `T far * near pascal NAME[]`, upper case

VALUE_CALLEES: set[str] = set()  # routines taking TObject and no far pointer: a pointer goes by value

FAR_RESULTS: set[str] = set()  # functions declared `T far * far pascal NAME(...)`, upper case

def flags_dead(lines: list[str], start: int, seen: frozenset[int] = frozenset()) -> bool:
    """True when every path from start rewrites the flags before reading them.

    `inc`/`dec` leave CF unchanged and a shift by zero leaves all flags, so
    only full writers end the search; anything that reads flags, or an
    unknown jump target, keeps them live.
    """
    i = start
    while i < len(lines):
        if i in seen:
            return True
        seen = seen | {i}
        q = parse(lines[i])
        if q is None:
            i += 1
            continue
        mnem, ops = q
        if mnem in ("call", "ret", "retf"):
            return True  # flags are not part of either calling convention
        if mnem == "jmp":
            target = label_index(lines, ops[0].split()[-1])
            return target is not None and flags_dead(lines, target, seen)
        if mnem.startswith(("j", "loop", "set")) or mnem in ("adc", "sbb", "pushf", "lahf", "rcl", "rcr", "cmc",
                                                            "ljmp", "aaa", "aas", "daa", "das", "salc", "db"):
            return False
        if mnem in ("add", "sub", "and", "or", "xor", "cmp", "test", "neg"):
            return True
        if mnem in ("shl", "sar", "shr") and ops[-1].isdigit() and ops[-1] != "0":
            return True
        i += 1
    return False

RESULT: set[str] = set()

LONG_PROCEDURE = 1000  # bytes

INVERSE = {"je": "jne", "jne": "je", "jl": "jge", "jge": "jl", "jg": "jle", "jle": "jg", "jb": "jae", "jae": "jb",
           "ja": "jbe", "jbe": "ja", "jz": "jnz", "jnz": "jz", "jc": "jnc", "jnc": "jc", "js": "jns", "jns": "js"}

STRING_PARAM = "STRPARAM"  # `StrParam(Copy, Arg)` in C: Delphi's copy of a value `string` parameter

RECORD_PARAM = "RECORDPARAM"  # `RecordParam(Copy, Arg, Size)` in C: Delphi's copy of a value record parameter

WITH_CALL = False  # `/* WITH CALL */`: the routine's pointer to a call's result is Pascal's `with F()^`, kept in ES:DI

NEGATED_COMPARE = False  # `/* NEGATED COMPARE */`: the routine's LongInt `>=` is `not (X < Y)` in the Pascal

TYPECASTS = False  # `/* TYPECASTS */`: the routine reads its pointers through typecasts, and Delphi loads each anew

IF_CHAIN = False  # `/* IF CHAIN */`: the routine's if-chains are Pascal `if`s, not a `case`: compares stay in memory

ARM_CALLS = False  # `/* ARM CALLS */` on the routine being rewritten: each if/else arm ends with its own call statement

STRING_CALLEES: set[str] = set()  # routines with a hidden `string` result pointer (`/* STRING RESULT */`)

# routines with `var` or string reference parameters (`/* REF ARGS */`; `/* REF ARGS 1 3 */` names them by their position
# among the pointer parameters): NAME -> positions, 0 for all, none for `/* VALUE ARGS */`
REF_CALLEES: dict[str, set[int]] = {}

FILE_STAYS: set[str] = set()  # `/* FILE STAYS */`: routines that leave their file argument on the stack

from pas2bcc.asmopt_pointers import (  # noqa: E402, F401
    _assigned_value,
    _boolean_join,
    _compared_al,
    _es_di_free,
    _es_di_holds,
    _may_alias,
    _named_value,
    _next_callee,
    _pushed_kinds,
    callee_pushes,
    class_reference,
    code_literal,
    compiled_frames,
    embedded_param_call,
    embedded_self_call,
    far_args,
    far_field_args,
    far_global_index,
    frame_les_reload,
    frame_pointer_args,
    global_les_reload,
    indexed_far_arg,
    indexed_pointer_copy,
    local_pointer_slots,
    local_reference,
    near_element_arg,
    nested_string_result,
    object_lifetime,
    pointer_slots,
    record_param,
    reload_pass,
    result_pointer,
    sink_les,
    spilled_element,
    split_names,
    store_order,
    string_param,
    string_result_reuse,
    typecast_reload,
    unread_with,
    unspilled_with,
    unstored_with,
    virtual_self,
    with_copy,
    with_field_pointer,
    with_pointer_copy,
    with_reload,
    with_temporary,
)
from pas2bcc.asmopt_arith import (  # noqa: E402, F401
    LONG_CALL,
    LONG_CONDITIONS,
    LONG_RIGHT_FIRST,
    TIMES_SIX,
    WORD_RIGHT_FIRST,
    _displacement,
    _long_copy,
    _swapped_long_copy,
    abs_encoding,
    bool_or_value,
    boolean_increment,
    byte_below_zero,
    byte_index,
    compare_through_ax,
    constant_minus_long,
    delphi_arith,
    divide_order,
    divisor_in_cx,
    double_division,
    double_memory_operands,
    double_statements,
    double_table_element,
    double_temporary,
    element_long_store,
    far_factors,
    field_add,
    field_zero,
    global_compared_first,
    held_divisor,
    held_quotient,
    idioms,
    indexed_long_store,
    left_before_pointer,
    long_abs,
    long_add_element,
    long_and_constant,
    long_call_compare,
    long_compare_order,
    long_compare_pair,
    long_copy_names,
    long_div_args,
    long_low_word,
    long_mul_operands,
    long_negate,
    long_negated,
    long_order,
    long_right_first,
    long_store,
    long_sum_order,
    long_test,
    long_value_first,
    method_store,
    near_long_store,
    odd_test,
    pair_copy_names,
    parameter_compared_first,
    part_value,
    popped_compare,
    pushed_double,
    remainder_operand,
    scale_by_six,
    set_mask,
    set_test,
    split_add,
    stacked_field_value,
    stacked_long_store,
    stored_value_first,
    subtract_order,
    swapped_long,
    system_reals,
    times_six,
    unsigned_product,
    widened_store,
    word_right_first,
    zero_word_store,
)
from pas2bcc.asmopt_index import (  # noqa: E402, F401
    BYTE_INDEXED_SUM,
    COLUMN_OPS,
    REPEAT_LIMIT,
    _add_si,
    _frame_element,
    _held_index,
    _index_start,
    _scaled_index,
    _value_first,
    byte_indexed_sum,
    byte_indexed_sum_marked,
    column_first,
    element_index_order,
    enclosing_compare_order,
    enclosing_frame_kept,
    enclosing_frame_passed,
    enclosing_local,
    enclosing_long_add,
    enclosing_operand_last,
    enclosing_self_reload,
    far_table_2d,
    field_index_first,
    first_field,
    frame_array_index,
    frame_array_sum,
    index_order,
    index_through_di,
    indexed_field_arg,
    kept_bx,
    near_table_2d,
    pointer_table_character,
    record_elements,
    remainder_row,
    rename_bx,
    repeat_address,
    row_pointer_element,
    table_elements,
    value_in_si,
)
from pas2bcc.asmopt_flow import (  # noqa: E402, F401
    SHORT_JCC,
    SHORT_REACH,
    UNCROSS_LIMIT,
    _drop_label,
    _own_calls,
    _shared_store,
    _table_above,
    approximate_size,
    arm_ends,
    assembler_forms,
    case_register,
    collapse_branches,
    counted_loop_entry,
    for_entry,
    inline_parts,
    jump_to_next,
    long_loops,
    passes_arm,
    pretested_loops,
    rotate_loops,
    shared_exit,
    single_exit,
    splice_parts,
    switch_dispatch,
    table_first,
    uncross,
    unshort_jumps,
    unthread,
)


def rewrite_proc(body: list[str], result: set[str], pointers: set[int], frame: int | None = None) -> list[str]:
    global RESULT, POINTERS  # read by dead() and far_args(); one procedure is rewritten at a time
    RESULT, POINTERS = result, pointers
    body = arm_ends(body)
    body = system_reals(double_division(double_temporary(double_statements(double_table_element(double_memory_operands(body)), frame), frame)))
    body = assembler_forms(field_add((list if IF_CHAIN else case_register)(column_first(zero_word_store(for_entry(rotate_loops(long_loops(near_long_store(long_mul_operands(far_factors(long_div_args(divisor_in_cx(table_elements(long_store(record_elements(first_field(row_pointer_element(pointer_table_character(enclosing_self_reload(enclosing_local(byte_indexed_sum_marked(method_store(body)))))))))))))))))))))), frame)
    rules = [parameter_compared_first, odd_test, spilled_element, local_reference, delphi_arith, collapse_branches, boolean_increment, reload_pass, uncross, nested_string_result, long_order, swapped_long, index_order, store_order, with_temporary, sink_les, rename_bx, byte_indexed_sum, with_field_pointer, remainder_row, frame_array_index, indexed_field_arg, constant_minus_long, indexed_far_arg, with_pointer_copy,
             divide_order, embedded_self_call, far_args, frame_pointer_args, with_temporary, virtual_self, far_field_args, lambda x: reload_pass(x, frame_only=True), unspilled_with, idioms, store_order, pair_copy_names, subtract_order, index_order, repeat_address, string_param, string_result_reuse, indexed_long_store, near_element_arg, unthread, long_copy_names, part_value, times_six, abs_encoding, code_literal, class_reference, far_global_index, unread_with, far_table_2d, stored_value_first, popped_compare, byte_below_zero, unsigned_product, field_zero, long_right_first, long_abs, long_negated, pushed_double, long_low_word, set_mask, stacked_long_store, stacked_field_value, long_value_first, word_right_first, long_call_compare, widened_store, long_compare_pair, long_compare_order, jump_to_next, remainder_operand, frame_array_index, long_add_element, near_table_2d, scale_by_six, result_pointer, record_param, single_exit, frame_array_sum, embedded_param_call, element_index_order, compare_through_ax, long_sum_order, left_before_pointer, held_divisor, global_compared_first, element_long_store, frame_les_reload, counted_loop_entry, shared_exit, indexed_pointer_copy, with_reload, typecast_reload, set_test, long_and_constant, long_negate, byte_index, field_index_first, bool_or_value, global_les_reload, object_lifetime, long_test, enclosing_compare_order, enclosing_long_add, enclosing_operand_last, enclosing_frame_passed, enclosing_frame_kept, held_quotient, split_add, unshort_jumps]
    if any(re.search(r"\bjmp\tword ptr cs:", x) for x in body):
        rules[rules.index(rename_bx)] = switch_dispatch  # Delphi's `case` dispatch keeps BX
    for rule in rules:
        body = rule(body)
    return unstored_with(body, frame)


def significant_names(lines: list[str]) -> list[str]:
    """A name that straddles Borland's input buffer keeps all its characters in the listing; cut it like the others."""
    return [x if ";" in x else re.sub(rf"\b([A-Z_]\w{{{IDENT - 1}}})\w+", r"\1", x) for x in lines]


TRY_CALLS = {f"\tcall\tfar ptr {n}": n for n in ("TRYENTER", "TRYFINALLY", "TRYEXCEPT", "TRYEND", "TRYHANDLED")}  # rtl.h's TRY macros


def try_frames(lines: list[str], name: str) -> tuple[list[str], list[str]]:
    """Emit Delphi `try..finally`/`try..except` descriptors and replace `rtl.h` markers with exception frames (`finally` ends in `retf`; `except` jumps over)."""
    descriptors: list[str] = []
    out: list[str] = []
    open_frames: list[int] = []
    count = 0
    leave = ["\tpop\tword ptr DGROUP:EXCEPTLIST", "\tadd\tsp,6"]
    for x in lines:
        call = TRY_CALLS.get(x)
        if call is None:
            out.append(x)
            continue
        if call == "TRYENTER":
            count += 1
            open_frames.append(count)
        frame, handler, after = (f"{kind}{open_frames[-1]}@{name}" for kind in ("TRY", "HANDLER", "AFTER"))
        if call == "TRYENTER":
            out += [f"\tmov\tax,offset {frame}", "\tpush\tcs", "\tpush\tax", "\tpush\tbp", "\tpush\tword ptr DGROUP:EXCEPTLIST",
                    "\tmov\tword ptr DGROUP:EXCEPTLIST,sp"]
        elif call == "TRYFINALLY":
            descriptors += [f"{frame}:", "\tdw\t0", f"\tdd\t{handler}"]
            out += [*leave, f"\tmov\tax,offset {after}", "\tpush\tcs", "\tpush\tax", f"{handler}:"]
        elif call == "TRYEXCEPT":  # one handler, of every class
            descriptors += [f"{frame}:", "\tdw\t1,0,0", f"\tdd\t{handler}"]
            out += [*leave, f"\tjmp\t{after}", f"{handler}:"]
        else:
            out += ["\tretf" if call == "TRYEND" else "\tcall\tfar ptr DONEEXCEPT", f"{after}:"]
            open_frames.pop()
    if open_frames:
        raise ValueError(f"{name}: TRY without END_TRY")
    return descriptors, out


def _reset_globals() -> None:
    """Reset all module-level per-file/per-proc state so in-process calls stay isolated."""
    global UNCROSS_LABELS, RESULT, POINTERS, VAR_SLOTS, WITH_CALL, TYPECASTS, IF_CHAIN, ARM_CALLS
    global NEGATED_COMPARE, KEPT_ADDS, SPLIT_ADD, STRING_CALLEES, REF_CALLEES, FILE_STAYS
    global FAR_GLOBALS, CALLEE_PUSHES, ENCLOSED_CALLEES, FAR_RESULTS, VALUE_CALLEES, FAR_ARRAYS
    STATEMENT_LABELS.clear()
    UNCROSS_LABELS = itertools.count()
    RESULT = ALL_RESULT
    POINTERS = set()
    VAR_SLOTS = set()
    WITH_CALL = False
    TYPECASTS = False
    IF_CHAIN = False
    ARM_CALLS = False
    NEGATED_COMPARE = False
    KEPT_ADDS = set()
    SPLIT_ADD = None
    STRING_CALLEES = set()
    REF_CALLEES = {}
    FILE_STAYS = set()
    FAR_GLOBALS = set()
    CALLEE_PUSHES = {}
    ENCLOSED_CALLEES = set()
    FAR_RESULTS = set()
    VALUE_CALLEES = set()
    FAR_ARRAYS = set()


def main(argv: list[str] | None = None) -> int:
    _reset_globals()
    try:
        return _main(argv)
    finally:
        _reset_globals()


def _main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("input_asm", type=Path, help="Borland C++ 3.1 -S assembly input")
    parser.add_argument("output_asm", type=Path, help="rewritten assembly output")
    parser.add_argument("source_c", type=Path, help="corresponding flattened C source file")
    parser.add_argument("--splice", action="store_true", help="keep intra-file near calls as SPLICE_* fixups")
    args = parser.parse_args(argv)
    lines = significant_names(args.input_asm.read_text(encoding="latin-1").splitlines())
    source = canonical(args.source_c.read_text(encoding="latin-1"))
    lines = inline_parts(pretested_loops(lines), {name[:IDENT] for name in re.findall(r"^static\b[^;(=]*\b(\w+)\s*\(", source, re.M)})
    results = {name.upper()[:IDENT]: RESULT_HALVES.get(kind, ALL_RESULT) for kind, name in re.findall(
        r"^(\w+)\s+(?:far\s+|near\s+)?pascal\s+(\w+)\s*\(", source, re.M)}
    slots = pointer_slots(source)
    _hdr = r"(?:/\*[^\n]*\*/\s*\n)*(?:(?:unsigned|signed|struct)\s+)?\w+\s+(?:far\s*\*\s*)?(?:far\s+|near\s+)?pascal\s+(\w+)\s*\("
    # `/* FRAME n */` before a definition: the Pascal frame holds n bytes, not those Borland gives it.
    frames = compiled_frames(lines) | {name.upper()[:IDENT]: int(n) for n, name in re.findall(
        rf"/\* FRAME (\d+) \*/\s*\n{_hdr}", source)}
    for fn, local in local_pointer_slots(source, frames).items():
        slots[fn] = slots.get(fn, set()) | local
    # `/* STRING RESULT */` before a definition: the first parameter is Delphi's hidden `string` result pointer,
    # which the caller pushes first and also pops, so the callee returns 4 bytes fewer.
    string_results = {name.upper()[:IDENT] for name in re.findall(rf"/\* STRING RESULT \*/\s*\n{_hdr}", source)}
    global REF_CALLEES
    REF_CALLEES = {name.upper()[:IDENT]: {int(x) for x in positions.split()} or {0} for positions, name in re.findall(
        r"/\* REF ARGS((?: \d)*) \*/\s*extern[^;(]*\bpascal\s+(\w+)\s*\(", source)}
    REF_CALLEES |= {name.upper()[:IDENT]: set() for name in re.findall(
        r"/\* VALUE ARGS \*/\s*extern[^;(]*\bpascal\s+(\w+)\s*\(", source)}
    global STRING_CALLEES
    STRING_CALLEES = string_results | {name.upper()[:IDENT] for name in re.findall(
        r"/\* STRING RESULT \*/\s*(?:/\* REF ARGS[ \d]* \*/\s*)?extern[^;(]*\bpascal\s+(\w+)\s*\(", source)}
    global FILE_STAYS
    FILE_STAYS = {name.upper()[:IDENT] for name in re.findall(r"/\* FILE STAYS \*/\s*extern[^;(]*\bpascal\s+(\w+)\s*\(", source)}
    global FAR_GLOBALS, CALLEE_PUSHES, ENCLOSED_CALLEES, FAR_RESULTS, VALUE_CALLEES, FAR_ARRAYS, ARM_CALLS, IF_CHAIN, TYPECASTS, WITH_CALL, NEGATED_COMPARE
    FAR_ARRAYS = {n.upper()[:IDENT] for n in re.findall(r"^extern[^;(]*\bfar\s*\*\s*near\s+pascal\s+(\w+)\s*\[\d*\]\s*;",
                                              source, re.M)}
    VALUE_CALLEES = {n.upper()[:IDENT] for n, params in re.findall(r"\bpascal\s+(\w+)\s*\(([^)]*)\)\s*;",
                                                   source)
                     if "TObject" in params and "*" not in params}
    FAR_RESULTS = {n.upper()[:IDENT] for n in re.findall(r"\bfar\s*\*\s*far\s+pascal\s+(\w+)\s*\(",
                                               source)}
    CALLEE_PUSHES = callee_pushes(source)
    ENCLOSED_CALLEES = {name.upper()[:IDENT] for name in re.findall(r"\bpascal\s+(\w+)\s*\([^)]*\bEnclosing\)", source)}
    FAR_GLOBALS = {n.upper()[:IDENT] for n in re.findall(r"^extern[^;(]*\bfar\s*\*\s*near\s+pascal\s+(\w+)\s*;",
                                               source, re.M)}
    arm_calls = {name.upper()[:IDENT] for name in re.findall(rf"/\* ARM CALLS \*/\s*\n{_hdr}", source)}
    with_calls = {name.upper()[:IDENT] for name in re.findall(rf"/\* WITH CALL \*/\s*\n{_hdr}", source)}
    if_chains = {name.upper()[:IDENT] for name in re.findall(rf"/\* IF CHAIN \*/\s*\n{_hdr}", source)}
    typecasts = {name.upper()[:IDENT] for name in re.findall(rf"/\* TYPECASTS \*/\s*\n{_hdr}", source)}
    negated = {name.upper()[:IDENT] for name in re.findall(rf"/\* NEGATED COMPARE \*/\s*\n{_hdr}", source)}
    global KEPT_ADDS, SPLIT_ADD, VAR_SLOTS
    split_adds = {name.upper()[:IDENT]: (int(n), int(k)) for n, k, name in re.findall(
        rf"/\* ADD (\d+) SUBTRACT (\d+) \*/\s*\n{_hdr}", source)}
    negative_adds = {name.upper()[:IDENT]: set(values.split()) for values, name in re.findall(
        rf"/\* ADD NEGATIVE ([\d ]+) \*/\s*\n{_hdr}", source)}
    small_frames: list[str] = []
    name = ""
    out: list[str] = []
    body: list[str] | None = None
    for line in lines:
        if re.search(r"\bproc\b", line):
            name = line.split()[0]
            out.append(line)
            body = []
            copies_with = False
        elif re.search(r"\bendp\b", line) and body is not None:
            ARM_CALLS = name in arm_calls
            IF_CHAIN = name in if_chains
            TYPECASTS = name in typecasts
            NEGATED_COMPARE = name in negated
            WITH_CALL = name in with_calls
            KEPT_ADDS = negative_adds.get(name, set())
            SPLIT_ADD = split_adds.get(name)
            own = REF_CALLEES.get(name, set())
            VAR_SLOTS = {at for i, at in enumerate(sorted(slots.get(name, set()), reverse=True), 1) if own & {0, i}}
            try:
                body = rewrite_proc(body, set() if name.startswith("PART") else results.get(name, ALL_RESULT), slots.get(name, set()) if not name.startswith("PART") else {
                    -int(m[1]) for x in body if (m := re.fullmatch(r"\tles\t\w+,dword ptr \[bp-(\d+)\]", x))}, frames.get(name))
            except ValueError as e:
                small_frames.append(f"{name}: {e}")
            if name in string_results:
                body = [re.sub(r"^(\tret\t)(\d+)$", lambda m: f"{m.group(1)}{int(m.group(2)) - 4}", x) for x in body]
            descriptors, body = try_frames(body, name)
            out[-1:-1] = descriptors
            out.extend(body)
            out.append(line)
            body = None
        elif body is not None:
            if (text := line.strip(" \t;")) and line.lstrip().startswith(";"):  # the next line of C source
                body = with_copy(body, name.startswith("PART")) if copies_with else body
                text = re.sub(r"^(?:const )?\w+ (?:far )?\*(?=With\w* = )", "", text)  # a declaration with its first value
                copies_with = name.startswith("PART") and re.match(r"L\.With\w* = &?[A-Z]", text) is not None or bool(re.fullmatch(r"(?:L\.)?With\w* = ENCLOSING_VALUE\([\w *]+, \w+, -?\d+\)", text) or re.fullmatch(r"(?:\w+\.)*With\w* = (?:&?|\([\w ]+\*\))\w[\w>.\[\] -]*;?", text))
            if not line.lstrip().startswith(";"):
                body.append(line)
            elif re.match(r"\s*;\t\s*\S", line) and body and (lm := LABEL.match(body[-1])):
                STATEMENT_LABELS.add(lm.group(1))  # a C statement starts at this label
        else:
            out.append(line)
    if small_frames:
        raise SystemExit("\n".join(small_frames))
    out = splice_parts(out)
    for divide in ("SYSDOUBLEDIVIDE", "SYSDIVIDEBYDOUBLE"):
        if any(x.endswith(f" {divide}") for x in out):
            end = next((k for k in reversed(range(len(out))) if parse(out[k]) == ("end", [])), len(out))
            out.insert(end, f"\textrn\t{divide}:far")
    # A far call to a procedure in this file: wasm would shorten it to `push cs; call near`, Delphi keeps the
    # relocated `call far` (9A, then a segment:offset fixup).
    local_far = {m.group(1) for x in out if (m := re.match(r"^(\w+)\tproc\tfar$", x))}
    if args.splice:
        # Spliced code lands at Pascal-built addresses: a near call into this file must stay a fixup
        # (kept from the build), not a displacement within this object's own layout.
        local_near = {m.group(1) for x in out if (m := re.match(r"^(\w+)\tproc\tnear$", x))}
        used = set()
        for k, x in enumerate(out):
            m = re.fullmatch(r"\tcall\tnear ptr (\w+)", x)
            if m and m.group(1) in local_near:
                out[k] = f"\tcall\tnear ptr SPLICE_{m.group(1)}"
                used.add(m.group(1))
        out = [f"\textrn\tSPLICE_{n}:near" for n in sorted(used)] + out
    for helper in ("F_LXMUL@", "F_LDIV@"):
        if any(helper in x for x in out) and not any(re.match(rf"\s*extrn\s+{helper}", x, re.I) for x in out):
            out = [f"\textrn\t{helper}:far"] + out
    out = [x for x in out if not re.fullmatch(rf"\s*extrn\s+({STRING_PARAM}|{RECORD_PARAM}):far", x, re.I)]
    calls: list[str] = []
    for x in out:
        m = re.fullmatch(r"\tcall\t(?:far|near) ptr (\w+)", x)
        if m and m.group(1) in local_far:
            if calls and calls[-1] == "\tpush\tcs":
                calls.pop()  # Borland's own short form of the same far call
            calls += ["\tdb\t9Ah", f"\tdd\t{m.group(1)}"]
        else:
            calls.append(x)
    out = calls
    markers = "|".join(TRY_CALLS.values())
    if any(re.fullmatch(rf"\s*extrn\s+({markers}):far", x, re.I) for x in out):
        out = ["\textrn\tEXCEPTLIST:word"] + ["\textrn\tDONEEXCEPT:far"] * any("DONEEXCEPT" in x for x in out) \
            + [x for x in out if not re.fullmatch(rf"\s*extrn\s+({markers}):far", x, re.I)]
    text = re.sub(r"\b([A-Za-z]\w*?)__(\w+)", r"\1@\2", "\n".join(table_first(out)))
    args.output_asm.write_text(text + "\n", encoding="latin-1")
    return 0


if __name__ == "__main__":
    sys.exit(main())
