"""Lower `return X;` to Delphi's single-exit `Result` local (distinct marker per exit prevents tail merging; see `arms.py`):

    { if (A) return X; return Y; }  ->  { T Result; if (A) { Result = X; goto leave; } Result = Y; leave: return Result; }

Leaves `return Result;`, `return L.Result;`, and `return Self;` unchanged.
"""
from __future__ import annotations

import re

from pas2bcc.loops import closing, masked

ROUTINE = re.compile(r"^((?:\w+[ *]+)+)(?:(?:NEAR|FAR|CDECL) )*(\w+)(?=\()", re.M)
RETURN = re.compile(r"\breturn\b(?=[\s(])")
KEPT = re.compile(r"(?:L\.)?Result|Self")


def _inside_loop(blank: str, body_start: int, pos: int) -> bool:
    """Whether `pos` lies inside a `for`/`while`/`do` loop within `blank[body_start:]`."""
    for lm in re.finditer(r"\b(?:for|while|do)\b", blank[body_start:pos]):
        p = body_start + lm.end()
        if lm[0] in ("for", "while"):
            lp = re.match(r"[\s\\]*\(", blank[p:])
            if lp is None:
                continue
            p = closing(blank, p + lp.end() - 1) + 1
        while p < len(blank) and blank[p] in " \t\n\\":
            p += 1
        if p < len(blank) and blank[p] == "{":
            if closing(blank, p) > pos:
                return True
        else:
            semi = blank.find(";", p)
            if semi >= pos:
                return True
    return False


def spell_results(text: str) -> str:
    """text with every returned value in a `Result` first, on the same lines."""
    blank = masked(text)
    out, at = [], 0
    for m in ROUTINE.finditer(blank):
        if m.start() < at or m[1].split()[0] in ("return", "else", "typedef"):
            continue
        body = re.compile(r"\s*\{").match(blank, closing(blank, m.end()) + 1)
        if body is None:
            continue
        end = closing(blank, body.end() - 1)
        kind = re.sub(r"\b(?:extern|static|CDECL)\b ?", "", m[1])
        kind = re.sub(r"\b(?:NEAR|FAR)\b ?(?!\*)", "", kind).strip()
        if kind == "void" or re.search(r"\bResult\b", blank[m.end():body.start()]):
            continue
        returns = [(r.start(), r.end(), blank.index(";", r.end())) for r in RETURN.finditer(blank, body.end(), end)]
        if not returns or any(not blank[a:b].strip() for _, a, b in returns) \
                or all(KEPT.fullmatch(blank[a:b].strip()) for _, a, b in returns):
            continue
        out += [text[at:body.end()], f" {kind} Result;"]
        at, jumps = body.end(), 0
        for start, value, stop in returns:
            last = not blank[stop + 1:end].strip(" \n}") and not _inside_loop(blank, body.end(), start)
            jumps += not last
            out += [text[at:start], "{ Result =", text[value:stop], "; }" if last else f"; _CX = 0x7800 + {len(out)}; goto leave; }}"]
            at = stop + 1
        out += [text[at:end], " leave:" if jumps else "", " return Result; }"]
        at = end + 1
    return "".join(out) + text[at:]
