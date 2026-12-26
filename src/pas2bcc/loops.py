"""Lower counted C `for` loops to Delphi's guard-once / bottom-test shape:

    for (I = A;; I++) { S if (I == E) break; }                      # A, E constants
    { I = A; if (I <= E) for (;; I++) { S if (I == E) break; } }    # otherwise

`I--` with `>=` counts down; compound conditions stay unchanged. `E` is re-read each pass (store once-evaluated ends in a local).
"""
from __future__ import annotations

import re

IGNORED = re.compile(r'/\*.*?\*/|"(?:\\.|[^"\\\n])*"|\'(?:\\.|[^\'\\\n])*\'', re.S)
_NON_NEWLINE = re.compile(r"[^\n]")
FOR = re.compile(r"\bfor \(")
STEP = {"++": "<=", "--": ">="}


def _blank_match(m: re.Match[str]) -> str:
    s = m[0]
    return " " * len(s) if "\n" not in s else _NON_NEWLINE.sub(" ", s)


def masked(text: str) -> str:
    """text with comments, strings and character constants blanked, at the same offsets."""
    return IGNORED.sub(_blank_match, text)


_BRACKET_RE = re.compile(r"[()\[\]{}]")


def bracket_pairs(text: str) -> dict[int, int]:
    """Map every `(`, `[`, `{` offset in `text` to its matching closing bracket offset (per bracket kind)."""
    pairs: dict[int, int] = {}
    parens: list[int] = []
    squares: list[int] = []
    braces: list[int] = []
    for m in _BRACKET_RE.finditer(text):
        ch = m[0]
        pos = m.start()
        if ch == "(":
            parens.append(pos)
        elif ch == ")":
            if parens:
                pairs[parens.pop()] = pos
        elif ch == "[":
            squares.append(pos)
        elif ch == "]":
            if squares:
                pairs[squares.pop()] = pos
        elif ch == "{":
            braces.append(pos)
        elif braces:
            pairs[braces.pop()] = pos
    return pairs


def closing(text: str, start: int) -> int:
    """The offset of the bracket that closes the one at start."""
    pair = {"(": ")", "{": "}", "[": "]"}[text[start]]
    depth = 0
    for k in range(start, len(text)):
        depth += (text[k] == text[start]) - (text[k] == pair)
        if not depth:
            return k
    raise ValueError(f"unclosed {text[start]} in {text[start:start + 60]!r}")


def is_constant(expression: str) -> bool:
    """Numbers and constant macros, which src/c spells in capitals."""
    return not re.search(r"[a-z]", re.sub(r"\b0x|(?<=[0-9A-F])[uUlL]+\b", "", expression))


def counted(header: str) -> tuple[str, str, str, str] | None:
    """`I = A; I <= E; I++` -> (I, A, E, step), or None for any other loop."""
    parts = [" ".join(p.replace("\\\n", " ").split()) for p in header.split(";")]
    if len(parts) != 3 or parts[2][-2:] not in STEP:
        return None
    variable, step = parts[2][:-2], parts[2][-2:]
    start, test = f"{variable} = ", f"{variable} {STEP[step]} "
    if not parts[0].startswith(start) or not parts[1].startswith(test) or re.search(r"&&|\|\||[?,]", parts[1]):
        return None
    return variable, parts[0][len(start):], parts[1][len(test):], step


def _has_unnested_continue(body: str) -> bool:
    """Whether `body` has a `continue;` belonging to the enclosing loop rather than a nested loop."""
    pos, n = 0, len(body)
    token = re.compile(r"\b(?:for|while|do|continue)\b")
    while m := token.search(body, pos):
        kw = m[0]
        if kw == "continue":
            if re.match(r"\s*;", body[m.end():]):
                return True
            pos = m.end()
            continue
        p = m.end()
        if kw in ("for", "while"):
            lp = re.match(r"[\s\\]*\(", body[p:])
            if lp is None:
                pos = p
                continue
            p = closing(body, p + lp.end() - 1) + 1
        while p < n and body[p] in " \t\n\\":
            p += 1
        if p < n and body[p] == "{":
            p = closing(body, p) + 1
            if kw == "do":
                semi = body.find(";", p)
                p = semi + 1 if semi >= 0 else n
        else:
            semi = body.find(";", p)
            p = semi + 1 if semi >= 0 else n
        pos = p
    return False


def _literal_int(expr: str) -> int | None:
    s = re.sub(r"[uUlL]+$", "", expr.strip())
    try:
        return int(s, 0)
    except ValueError:
        return None


def spell_out(text: str) -> str:
    """text with every counted loop as Borland must see it, on the same lines."""
    blank = masked(text)
    for m in reversed(list(FOR.finditer(blank))):
        end = closing(blank, m.end() - 1)
        loop = counted(text[m.end():end])
        if loop is None:
            continue
        variable, first, last, step = loop
        body = re.compile(r"[\s\\]*\{").match(blank, end + 1)
        if body is None:
            raise ValueError(f"a counted loop needs braces: {text[m.start():end + 1]}")
        close = closing(blank, body.end() - 1)
        if _has_unnested_continue(blank[body.end():close]):
            continue
        lines = "".join(re.findall(r"\\?\n", text[m.start():body.end()]))
        leave = f"if ({variable} == {last}) break; }}"
        a_lit, b_lit = _literal_int(first), _literal_int(last)
        empty_literal = a_lit is not None and b_lit is not None and ((step == "++" and a_lit > b_lit) or (step == "--" and a_lit < b_lit))
        if is_constant(first) and is_constant(last) and not empty_literal:
            head = f"for ({variable} = {first};; {variable}{step}) {{{lines}"
        else:
            head = f"{{ {variable} = {first}; if ({variable} {STEP[step]} {last}) for (;; {variable}{step}) {{{lines}"
            leave += " }"
        for old, new in ((slice(close, close + 1), leave), (slice(m.start(), body.end()), head)):
            text = text[:old.start] + new + text[old.stop:]
            blank = blank[:old.start] + masked(new) + blank[old.stop:]
    return text
