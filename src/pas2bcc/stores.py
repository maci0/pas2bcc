"""Precompute non-constant RHS before indexed cell stores (matching Delphi register order: AX/DX/CX per varying subscript):

    Slots[I].Kind = F(X);  ->  _DL = F(X); Slots[I].Kind = _DL;
    Map[X][Y] = F(X);      ->  _CL = F(X); Map[X][Y] = _CL;

32-bit RHS uses `rtl.h`'s `LONG_STORE` on stack; constants store directly.
"""
from __future__ import annotations

import re
from bisect import bisect_left

from pas2bcc.cases import Types, constant, outer
from pas2bcc.loops import closing, masked

STORE = re.compile(r"(?<=[;{}):\s])((?!_|return\b|else\b)[A-Za-z(*](?:[^;{}=\n]|\n\s*(?=[.\[]|->))*?[\w\])]) =(?=[\s\\])")
HOLDS = {1: {"_AL": "_DL", "_AX": "_DX"}, 2: {"_AL": "_CL", "_AX": "_CX"}, 3: {"_AX": "_SI"}}
REGISTER = re.compile(r"(?:^|= )_[A-DS][XLHI]\)*$")  # the value is in one already


def is_constant(expression: str, macros: dict[str, str]) -> bool:
    try:
        constant(expression, macros)
    except (ValueError, SyntaxError):
        return False
    return True


def subscripts(lvalue: str, macros: dict[str, str]) -> int:
    """The most subscripts that vary in one cell of an lvalue."""
    lvalue = lvalue.strip()
    count, most, end = 0, 0, 0
    for m in re.finditer(r"\[", outer(lvalue)):
        if re.search(r"[-+*/%&|<>,] ", lvalue[end:m.start()]):
            count = 0  # another cell
        end = closing(lvalue, m.start())
        index = lvalue[m.end():end]
        count += not is_constant(index, macros)
        most = max(most, count, subscripts(index, macros))
    if lvalue.startswith("("):
        most += subscripts(lvalue[1:closing(lvalue, 0)], macros)
    return most


def direct(lvalue: str, at: int, types: Types) -> bool:
    """Whether DI alone reaches a cell: one of an array in the data segment or the frame, by a word variable."""
    m = re.match(r"(?:\(*(?:\(\w[\w ]*\*\) ?&)?)([\w.]+)(?:\[\d+\])?\)*(?: [-+] \d+\))?(?=\[)", lvalue.strip())
    if m is None or m[1].split(".")[-1] in types.pointers or m[1].split(".")[0] in types.pointers:
        return False
    index = lvalue.strip()[m.end() + 1:closing(lvalue.strip(), m.end())]
    index = re.sub(r" [-+] \w+$", "", index)
    return bool(re.fullmatch(r"[\w.]+", index)) and types.register(index, at) == "_AX"


def wide(lvalue: str, at: int, types: Types) -> bool:
    """Whether a cell has 32 bits."""
    kind = types.of(lvalue, at) or ""
    levels = outer(types.expanded(lvalue, at)).count("[")
    return types.structs.get(kind, {}).get("", kind) in ("long", "int32_t", "uint32_t") and getattr(kind, "levels", 0) <= levels


def waits(cell: str, value: str, at: int, types: Types) -> bool:
    """Whether a 32-bit value waits on the stack for a cell's address."""
    varying = [index for m in re.finditer(r"\[", cell) if not is_constant(index := cell[m.end():closing(cell, m.start())], types.values)]
    base = re.match(r"(?:\(\w+ \*+\)|\W)*(\w+)([^\[]*)", cell)
    if not varying or base is None or base[1] not in types.globals and "->" not in base[2]:
        return False  # an address without a register, or in the frame
    if any(re.search(r"\w\(", index) for index in varying[:-1]):
        return False  # Borland already computes the value before a row that calls a routine
    variable = re.fullmatch(r"[\w.()]+", value := types.expanded(value, at).strip()) is not None and re.search(r"\w\(", value) is None
    return not variable or len(varying) > 1 or "->" in varying[0] or re.match(r"\(*\*\(int32_t \*\)", cell) is not None


def arguments(name: str, at: int, types: Types) -> list[tuple[int, int, str]]:
    """Where each argument for a parameter of the macro around an offset starts and ends, with its text."""
    k = bisect_left(types.macros, at, key=lambda macro: macro[0]) - 1
    start, macro, names, body = types.macros[k]
    found = []
    for use in re.compile(rf"\b{macro}\(").finditer(types.blank, start + body[1]):
        close = closing(types.blank, use.end() - 1)
        inside = types.blank[use.end():close]
        cuts = [-1, *(i for i, ch in enumerate(outer(inside)) if ch == ","), len(inside)]
        i = (names or []).index(name)
        first, last = use.end() + cuts[i] + 1, use.end() + cuts[i + 1]
        text = types.blank[first:last].strip()
        found += arguments(text, use.start(), types) if text in types.macro_parameters(use.start()) else [(first, last, text)]
    return found


def settled(text: str, types: Types) -> bool:
    """Whether an argument is a constant or in a register."""
    return is_constant(types.expanded(text, len(types.blank)), types.values) or REGISTER.search(text) is not None


def spell_arguments(text: str) -> str:
    """text with the register around the arguments that a macro stores, where some of its uses pass a constant."""
    blank = masked(text)
    types = Types(text)
    edits: dict[tuple[int, int], str] = {}
    for start, cell, middle, end in stores(blank, text):
        value = text[middle:end].strip(" \n\\\t")
        if value not in types.macro_parameters(start):
            continue
        given = arguments(value, start, types)
        if any(settled(x, types) for *_, x in given) and (register := holder(text[start:cell], "Value", start, types)) and register[0] == "_":
            edits.update({(a, b): register for a, b, x in given if not settled(x, types)})
    non_overlapping: list[tuple[tuple[int, int], str]] = []
    last_end = -1
    for span, register in sorted(edits.items(), key=lambda kv: (kv[0][0], -kv[0][1])):
        if span[0] >= last_end:
            non_overlapping.append((span, register))
            last_end = span[1]
    for (a, b), register in reversed(non_overlapping):
        text = f"{text[:a]}({register} = {text[a:b].strip()}, {register}){text[b:]}"
    return text


def holder(lvalue: str, value: str, at: int, types: Types) -> str | None:
    """The register that holds the value of a store at an offset, None if it needs none."""
    if lvalue.count("(") != lvalue.count(")") or value.count("(") != value.count(")") \
            or REGISTER.search(value) or is_constant(value, types.values):
        return None
    if value.strip() in types.macro_parameters(at):
        if any(settled(text, types) for *_, text in arguments(value.strip(), at, types)):  # spell_arguments does the others
            return None
    elif value.strip() in types.parameters(at):
        return None
    try:
        lvalue, use = types.actual(lvalue, at)  # where a macro is used first
        cell = types.expanded(lvalue, use)
        varying = subscripts(cell, types.values)
        if varying == 1 and direct(cell, use, types):
            return None
        if wide(lvalue, use, types):
            return "LONG_STORE" if waits(cell, value, at, types) else None
        width = types.register(lvalue, use) or ""
        if not varying and width == "_AL" and "*" not in cell and sums(value, at, types):
            return "_AL"
        base = re.match(r"(\w+)\[[^\[]*\]\[", cell)
        if varying == 2 and base and base[1] in types.globals and base[1] not in types.pointers:
            varying = 1  # a table in the data segment: DI holds its row
        return HOLDS.get(varying, {}).get(width)
    except ValueError:  # a macro's parameter list or half an expression
        return None


def sums(value: str, at: int, types: Types) -> bool:
    """Whether a value is a 16-bit sum, of which a byte cell keeps the low half."""
    value, at = types.actual(value.strip(), at)
    value = types.expanded(value, at).strip()
    while value.startswith("(") and closing(value, 0) == len(value) - 1:
        value = value[1:-1].strip()
    return re.search(r" [-+%] ", outer(value)) is not None


def stores(blank: str, text: str | None = None) -> list[tuple[int, int, int, int]]:
    """Where each store starts, its cell ends, its value starts, and the value ends."""
    found = []
    seen = re.sub(r"^#define \w+(?:\([^)]*\))?", lambda m: ";" * len(m[0]), blank, flags=re.M)
    src = text if text is not None else blank
    for m in STORE.finditer(seen):
        line = blank.rfind("\n", 0, m.start()) + 1
        macro = blank.startswith("#define", line) or blank[max(line - 2, 0):line] == "\\\n"
        end = re.compile(r"[;{}]|(?<!\\)\n" if macro else r"[;{}]").search(blank, m.end())
        start = m.start()
        while word := re.compile(r"(?:if|while|for|switch) (?=\()|else |do ").match(seen, start):
            if seen[word.end()] != "(" or word[0] in ("else ", "do "):
                start = word.end()
            else:
                close = closing(seen, word.end()) + 1
                while close < len(seen) and seen[close] in " \t":
                    close += 1
                start = close
        if end and start < m.end(1):
            middle = m.end()
            while middle < end.start() and src[middle] in " \t":
                middle += 1
            if re.search(r"(?<![=!<>])=(?!=)", outer(blank[middle:end.start()])):
                continue
            found.append((start, m.end(1), middle, end.start()))
    return found


def spell_stores(text: str) -> str:
    """text with every store that Delphi makes through a register as Borland must see it, on the same lines."""
    text = spell_arguments(text)
    blank = masked(text)
    types = Types(text)
    for start, cell, middle, end in reversed(stores(blank, text)):
        lvalue, value = text[start:cell], text[middle:end]
        if register := holder(lvalue, value, start, types):
            kept = len(value) - len(value.rstrip(" \n\\\t"))
            val_body, val_tail = value[:len(value) - kept], value[len(value) - kept:]
            if register == "LONG_STORE":
                text = f"{text[:start]}LONG_STORE({val_body}, &{lvalue}){val_tail}{text[end:]}"
                continue
            if register == "_AL":
                text = f"{text[:middle]}(_AX = {val_body.strip()}, _AL){val_tail}{text[end:]}"
                continue
            if register[2] == "L" and sums(val_body, start, types):
                val_body = f"(_AX = {val_body.strip()}, _AL)"
            alone = blank[:start].rstrip(" \t\n\\")[-1:] in (";", "{", "}")  # else it may be the only statement of an `if`
            text = f"{text[:start]}{register} = {val_body}{';' if alone else ','} {lvalue} = {register}{val_tail}{text[end:]}"
    return text
