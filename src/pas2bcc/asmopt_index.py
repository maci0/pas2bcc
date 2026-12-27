"""Array/table indexing, register renaming, and enclosing-frame rules for `asmopt`."""

from __future__ import annotations

import re

import pas2bcc.asmopt as _m


def frame_array_index(lines: list[str]) -> list[str]:
    """`A[I]` on an array in the frame: Borland forms the address, `lea ax,[bp-n]; add di,ax; ss:[di]`; Delphi `[bp+di-n]`,
    for both halves of a LongInt too."""
    out = list(lines)
    for i in range(len(out) - 2):
        lea = _m.parse(out[i])
        m = re.fullmatch(r"word ptr \[bp-(\d+)\]", lea[1][1]) if lea and lea[0] == "lea" and lea[1][0] in ("ax", "cx", "dx") else None
        if not m or lea is None:
            continue
        base, k = lea[1][0], i + 1
        while k < len(out) and (q := _m.parse(out[k])) and q[0] in ("mov", "shl") and q[1][0] == "di" and base not in _m.regs_in(q[1][1]):
            k += 1  # the index, loaded between the two
        end = k + 1
        while end < len(out) and ("ss:[di" in out[end] or end > k + 1 and re.match(r"\tj[gl]\t", out[end]) and "ss:[di" in out[end + 1] + out[end + 2] or end == k + 1 and _m.parse(out[end]) == ("xor", ["ax", "ax"])
                                  or end < k + 3 and re.fullmatch(r"\tmov\t[ad]x,word ptr \[bp-\d+\]", out[end])):
            end += 1
        if k < len(out) and _m.parse(out[k]) == ("add", ["di", base]) and (later := _value_first(out, i, k, int(m.group(1)))):
            return frame_array_index(later)
        if k >= len(out) or _m.parse(out[k]) != ("add", ["di", base]) or not any("ss:[di" in x for x in out[k + 1:end]) or not _m.dead(out, end, {"di"}) \
                or not _m.dead(out, k + 1, {base}):
            continue
        n = int(m.group(1))
        if _m.parse(out[k + 1]) and re.fullmatch(r"\tmov\tword ptr ss:\[di(\+\d+)?\],0", out[k + 1]) and end == k + 2 and _m.dead(out, end, {"ax"}):
            out[k + 1:k + 2] = ["\txor\tax,ax", out[k + 1][:-1] + "ax"]
            end += 1
        out[k:end] = [re.sub(r"ss:\[di(?:\+(\d+))?\]", lambda g, _n=n: f"[bp+di-{_n - int(g[1] or 0)}]", x) for x in out[k + 1:end]]
        del out[i]
        return frame_array_index(out)
    return out


def _value_first(out: list[str], lea: int, add: int, depth: int) -> list[str] | None:
    """`A[I] := X` or `V + A[I]` on Words, A at [bp-depth], its address formed at lines lea and add: Delphi has X or V in
    AX before the index."""
    first = lea
    while first > 0 and (q := _m.parse(out[first - 1])) and q[0] in ("mov", "shl", "add", "inc", "dec") and q[1][0] == "di":
        first -= 1
        if q[0] == "mov":
            break
    use = next((e for e in range(add + 1, len(out)) if re.search(r"\bdi\b", out[e]) or not (q := _m.parse(out[e]))
                or q[0] in ("call", "push", "pop", "les") or q[0].startswith("j")), len(out))
    if use == len(out) or use == add + 1 or not re.fullmatch(r"\tmov\tdi,word ptr \[bp-\d+\]", out[first]) \
            or not re.fullmatch(r"\t(mov\tword ptr ss:\[di(\+\d+)?\],ax|(add|sub)\tax,word ptr ss:\[di(\+\d+)?\])", out[use]) \
            or not _m.dead(out, use + 1, {"di"}):
        return None
    element = re.sub(r"ss:\[di(?:\+(\d+))?\]", lambda g: f"[bp+di-{depth - int(g[1] or 0)}]", out[use])
    return [*out[:first], *out[add + 1:use], *out[first:lea], *out[lea + 1:add], element, *out[use + 1:]]


def remainder_row(lines: list[str]) -> list[str]:
    """`T[X mod N]`: Borland scales the remainder in DX, Delphi in AX after `xchg dx,ax`. Its divisor is loaded last."""
    out = list(lines)
    for i in range(len(out) - 3):
        q = _m._parse_all(out[i:i + 4])
        if q and q[0][0] == "mov" and q[0][1][0] == "cx" and re.fullmatch(r"\d+", q[0][1][1]) and q[1][0] == "mov" and q[1][1][0] == "ax" \
                and "cx" not in _m.regs_in(q[1][1][1]) and q[2] in (("xor", ["dx", "dx"]), ("cwd", [])) and q[3][0] in ("div", "idiv"):
            out[i:i + 3] = [out[i + 1], out[i + 2], out[i]]
    for i in range(len(out) - 2):  # Delphi's divisor is always in CX
        q = _m._parse_all(out[i:i + 3])
        if q and q[0][0] == "mov" and q[0][1][0] in ("bx", "di") and re.fullmatch(r"\d+", q[0][1][1]) \
                and q[1] in (("xor", ["dx", "dx"]), ("cwd", [])) and q[2][0] in ("div", "idiv") and q[2][1] == [q[0][1][0]] \
                and "sub\tax,cx" in out[i - 1] and _m.dead(out, i + 3, {"cx", q[0][1][0]}):
            out[i:i + 3] = [out[i + 1], f"\tmov\tcx,{q[0][1][1]}", f"\t{q[2][0]}\tcx"]
    for i in range(1, len(out) - 2):
        q3 = _m._parse_all(out[i - 1:i + 2])
        if not q3 or q3[0][0] not in ("div", "idiv"):
            continue
        q = _m._parse_all(out[i - 1:i + 4])
        if q and len(q) == 5 and q[1][0] == "imul" and q[1][1][0] == "dx" and q[1][1][1].startswith("dx,") and q[2][0] == "add" \
                and q[2][1][0] == "dx" and q[2][1][1].startswith("offset ") and q[3:] == [("push", ["ds"]), ("push", ["dx"])] \
                and _m.dead(out, i + 4, {"ax", "dx", "di"}):  # passed by address
            out[i:i + 4] = ["\txchg\tdx,ax", f"\timul\tdi,ax,{q[1][1][1][3:]}", f"\tadd\tdi,{q[2][1][1]}", "\tpush\tds", "\tpush\tdi"]
            continue
        m = re.fullmatch(r"dx,(\d+)", q3[1][1][1]) if q3[1][0] == "imul" and q3[1][1][0] == "dx" and len(q3[1][1]) == 2 else None
        if m and q3[2][0] == "mov" and q3[2][1][1] == "dx" and q3[2][1][0] in ("bx", "di") and _m.dead(out, i + 2, {"ax", "dx"}):
            out[i:i + 2] = ["\txchg\tdx,ax", f"\timul\t{q3[2][1][0]},ax,{m.group(1)}"]
        elif q3[1][0] == "shl" and q3[1][1][0] == "dx" and q3[2] == ("mov", ["cx", "dx"]) and _m.dead(out, i + 2, {"ax", "dx"}):
            out[i:i + 2] = ["\txchg\tdx,ax", f"\tshl\tax,{q3[1][1][1]}", "\tmov\tcx,ax"]
        elif q3[1][0] == "shl" and q3[1][1][0] == "dx" and q3[2] in (("add", ["bx", "dx"]), ("add", ["di", "dx"])) and _m.dead(out, i + 2, {"ax", "dx"}):
            out[i:i + 2] = ["\txchg\tdx,ax", f"\tshl\tax,{q3[1][1][1]}", f"\tadd\t{q3[2][1][0]},ax"]
        elif q and len(q) == 5 and q[1][0] == "shl" and q[1][1][0] == "dx" and q[2][0] == "les" and q[3] == ("add", [q[2][1][0], "dx"]) \
                and _m.dead(out, i + 3, {"ax", "dx"}):
            held = next((r for y in reversed(out[:i]) if (r := _m.parse(y)) is None and _m.LABEL.match(y) or r and (
                r[0] in ("les", "call") or r[1] and {"di", "es"} & _m.regs_in(r[1][0]) and not _m.is_mem(r[1][0]))), None)
            out[i:i + 3] = ["\txchg\tdx,ax", f"\tshl\tax,{q[1][1][1]}", *([] if held == q[2] else [out[i + 1]]), f"\tadd\t{q[2][1][0]},ax"]
    return out


def indexed_field_arg(lines: list[str]) -> list[str]:
    """`P^.Rows^[Index]` of power-of-two rows passed by address: Borland adds the scaled index to the pointer's low word,
    Delphi scales it first and forms the address in ES:DI."""
    out = list(lines)
    for i in range(len(out) - 7):
        q0 = _m.parse(out[i])
        held = bool(q0) and q0[0] == "mov"  # ES:DI points to P^ already
        q = _m._parse_all(out[i:i + (7 if held else 8)])
        if not q:
            continue
        if held:
            q = [("les", ["di", ""]), *q]
        if [x[0] for x in q] != ["les", "mov", "mov", "shl", "add", "sub", "push", "push"]:
            continue
        m = re.fullmatch(r"word ptr es:\[di\+(\d+)\]", q[1][1][1]) if q[0][1][0] == "di" and q[1][1][0] == "ax" else None
        if m and q[2][1][0] == q[3][1][0] == "dx" and q[4][1] == ["ax", "dx"] and q[5][1][0] == "ax" and re.fullmatch(r"\d+", q[5][1][1]) \
                and q[6][1] == [f"word ptr es:[di+{int(m.group(1)) + 2}]"] and q[7][1] == ["ax"] and _m.dead(out, i + 8 - held, {"ax", "dx", "di", "es"}):
            k = -int(q[5][1][1]) & 0xFFFF
            out[i:i + 8 - held] = [f"\tmov\tax,{q[2][1][1]}", f"\tshl\tax,{q[3][1][1]}", *([] if held else [out[i]]), f"\tles\tdi,dword ptr es:[di+{m.group(1)}]", "\tadd\tdi,ax",
                            f"\tdb\t81h,0C7h,{k & 0xFF},{k >> 8}", "\tpush\tes", "\tpush\tdi"]
            return indexed_field_arg(out)
    return out


def _held_index(lines: list[str], start: int) -> bool:
    """BX keeps a value: a column's offset added to a row's address in DI, or a term of a sum."""
    for x in lines[start:]:
        if (q := _m.parse(x)) and "bx" in _m.regs_in(" ".join(q[1])):
            return q[1][1:] == ["bx"]
    return False


def index_order(lines: list[str]) -> list[str]:
    out = list(lines)
    for i in range(len(out) - 1):
        a, b = _m.parse(out[i]), _m.parse(out[i + 1])
        if a and b and a[0] == "shl" and a[1][0] == "ax" and b[0] == "mov" and b[1][1] == "ax" \
                and b[1][0] in ("bx", "di") and _m.dead(out, i + 2, {"ax"}) \
                and not (b[1][0] == "bx" and _held_index(out, i + 2)):
            out[i], out[i + 1] = f"\tmov\t{b[1][0]},ax", f"\tshl\t{b[1][0]},{a[1][1]}"
    return out


def _scaled_index(lines: list[str], end: int) -> int | None:
    """Where the code before `end` that leaves a scaled index in AX starts: a variable, or a function of one argument."""
    k = end - 1
    while k > 0 and (q := _m.parse(lines[k])) and (q[0] in ("cbw", "imul", "shl") or q in (("mov", ["ah", "0"]), ("xor", ["ah", "ah"]))):
        k -= 1
    if k > 1 and (pk := _m.parse(lines[k])) and pk[0] == "call" and _m.parse(lines[k - 1]) == ("push", ["ax"]):
        k -= 2
    q = _m.parse(lines[k]) if k >= 0 else None
    if k == end - 1 or not (q and q[0] == "mov" and q[1][0] in ("ax", "al") and _m.is_mem(q[1][1])):
        return None
    if re.search(r"\[[bs][xi]", q[1][1]):
        k -= 1
        if k < 0 or not ((pk := _m.parse(lines[k])) and pk[0] == "les"):
            return None
    return k


def record_elements(lines: list[str]) -> list[str]:
    """`P^.Rows[I].Items[J]`: Borland adds the scaled I to P, then J, read through ES:SI around `push es; ..; pop es`;
    Delphi forms J first and keeps it in DX, or on the stack over a call in I."""
    out = list(lines)
    i = 0
    while i < len(out) - 6:
        i += 1
        q = _m._parse_all(out[i:i + 3])
        far = bool(q and q[0][0] == "les" and q[0][1][0] == "bx" and q[1:] == [("add", ["bx", "ax"]), ("push", ["es"])])
        stored = bool(q and q[0][0] == "mov" and q[0][1][0] == "dx" and _m.is_mem(q[0][1][1]) and q[1] == ("add", ["dx", "ax"]) and q[2][0] == "les")
        if not (far or stored) or (start := _scaled_index(out, i)) is None:
            continue
        at, last = i + 2 + far, ("add", ["bx" if far else "dx", "ax"])
        end = next((k for k in range(at + 1, min(at + 8, len(out) - 1)) if _m.parse(out[k]) == last), None)
        if end is None or far and _m.parse(out[end + 1]) != ("pop", ["es"]) or _scaled_index(out, end) != at:
            continue
        row, base, item = out[start:i], out[i:i + 2], [re.sub(r"\bsi\b", "bx", x) for x in out[at:end]]
        called = any((px := _m.parse(x)) and px[0] == "call" for x in row)
        if stored and called:
            continue
        if far:
            held, add = ("push\tax", ["\tpop\tax", "\tadd\tbx,ax"]) if called else ("mov\tdx,ax", ["\tadd\tbx,dx"])
        else:
            held, add = "mov\tcx,ax", ["\tadd\tdx,cx"]  # DX in long_store
        out[start:end + 1 + far] = [*item, f"\t{held}", *row, *base, *add]
    return out


def table_elements(lines: list[str]) -> list[str]:
    """`Table[I][J]` on a LongInt table in DGROUP: as `record_elements`, with J in Borland's DX."""
    out = list(lines)
    for i in range(1, len(out) - 5):
        q = _m.parse(out[i])
        if not (q and q[0] == "imul" and q[1][0] == "ax" and (start := _scaled_index(out, i + 1)) is not None):
            continue
        end = next((k for k in range(i + 1, min(i + 6, len(out) - 1)) if _m.parse(out[k]) == ("add", ["ax", "dx"])), None)
        if end is None or _m.parse(out[end + 1]) != ("mov", ["bx", "ax"]) or not (_m.parse(out[end - 1]) or [""])[0] == "shl":
            continue
        item = [re.sub(r"\bd([xlh])\b", r"a\1", x) for x in out[i + 1:end]]
        out[start:end + 2] = [*item, "\tmov\tdx,ax", *out[start:i], f"\timul\tbx,ax,{q[1][1].split(',')[-1]}", "\tadd\tbx,dx"]
    return out


def index_through_di(lines: list[str]) -> list[str]:
    """`mov bx,ax` read only as an address goes to DI: for a procedure where a rule put a LongInt in CX:BX."""
    out = list(lines)
    for i, x in enumerate(out):
        if _m.parse(x) != ("mov", ["bx", "ax"]):
            continue
        k = i + 1
        while k < len(out) and (_m.LABEL.match(out[k]) or (q := _m.parse(out[k])) and q[0] not in ("call", "jmp", "ret", "retf")
                                and not (q[1] and q[1][0] in _m.BYTE_PARTS["bx"])):
            k += 1
        uses = [j for j in range(i + 1, k) if "bx" in _m.regs_in(out[j])]
        if uses and all("[bx" in out[j] and "di" not in _m.regs_in(out[j]) for j in uses) \
                and not any("di" in _m.regs_in(out[j]) for j in range(i + 1, k)) \
                and _m.dead(out, k, {"bx", "di"}):
            for j in [i, *uses]:
                out[j] = re.sub(r"\bbx\b", "di", out[j])
    return out


def _index_start(lines: list[str], end: int) -> int | None:
    """Where the computation of an indexed ES:DI address ending at line `end` starts: `add di,ax`, back to its
    `imul ax,I,k` or the load of the index it scales in AX; or `add di,dx`, back to the load of the map column."""
    def ax_start(k: int) -> int | None:
        while k >= 0 and (p := _m.parse(lines[k])) and p[0] in ("imul", "shl", "xor", "dec", "inc", "add", "sub") and p[1][0] in ("ax", "ah"):
            if p[0] == "imul" and not p[1][1].startswith("ax,"):
                return k
            k -= 1
        p = _m.parse(lines[k]) if k >= 0 else None
        return k if p and p[0] == "mov" and p[1][0] in ("al", "ax") and _m.is_mem(p[1][1]) else None

    last = _m.parse(lines[end])
    column = last == ("add", ["di", "dx"])
    if column:
        end -= 1
        last = _m.parse(lines[end])
    les = _m.parse(lines[end - 1])
    if last != ("add", ["di", "ax"]) or not les or les[0] != "les" or les[1][0] != "di" or "di" in _m.regs_in(les[1][1]):
        return None
    start = ax_start(end - 2)
    if start is None or not column:
        return start
    load = _m.parse(lines[start - 1])
    if not load or load[0] != "mov" or load[1][0] != "dx":
        return None
    return ax_start(start - 2) if load[1][1] == "ax" else start - 1


def near_table_2d(lines: list[str]) -> list[str]:
    """`Table[Row][Column]` on a byte table in the data segment, the column in DX: Borland scales the row in AX and moves
    the sum to the index register, Delphi moves the row there first. A row of six is scaled by shifts through SI."""
    out = list(lines)
    for i in range(len(out) - 3):
        w = _m._parse_all(out[i:i + 4])
        if not (w and w[1] == ("add", ["ax", "dx"]) and w[2] == ("mov", ["di", "ax"]) and re.search(r"DGROUP:\w+(\+\d+)?\[di([+-]\d+)?\]", out[i + 3])
                and _m.dead(out, i + 3, {"ax", "dx"})):
            continue
        if w[0][0] == "shl" and w[0][1][0] == "ax":
            scale = [f"\tshl\tdi,{w[0][1][1]}"]
        elif w[0] == ("imul", ["ax", "ax,6"]) and _m.dead(out, i + 3, {"si"}):
            scale = ["\tshl\tdi,1", "\tmov\tsi,di", "\tshl\tdi,1", "\tdb\t01h,0F7h"]  # Delphi's `add di,si` encoding
        elif w[0][0] == "imul" and w[0][1][0] == "ax" and re.fullmatch(r"ax,\d+", w[0][1][1]):
            out[i:i + 3] = [f"\timul\tdi,{w[0][1][1]}", "\tadd\tdi,dx"]
            return near_table_2d(out)
        else:
            continue
        out[i:i + 3] = ["\tmov\tdi,ax", *scale, "\tadd\tdi,dx"]
        return near_table_2d(out)
    return out


def _add_si(lines: list[str]) -> list[str] | None:
    """`[bx+si+k]` -> `add bx,si; [bx+k]`: Delphi never uses two index registers on a far pointer. None where BX is read again."""
    out: list[str] = []
    added = False  # BX includes SI
    for i, x in enumerate(lines):
        q = _m.parse(x)
        if q and "[bx+si" in x:
            if not added:
                out.append("\tadd\tbx,si")
            added = True
            x = x.replace("[bx+si", "[bx")
        elif added and q and "bx" in _m.regs_in(" ".join(q[1] if q[0] not in ("mov", "les") or q[1][0] != "bx" else q[1][1:])):
            return None
        if q and q[0] in ("mov", "les") and q[1][0] == "bx" or added and _m.dead(lines, i + 1, {"bx"}):
            added = False
        if added and (_m.LABEL.match(x) or q and q[0].startswith("j")):
            return None
        out.append(x)
    return out


def value_in_si(lines: list[str]) -> list[str] | None:
    """A value C keeps in `_SI` across address computations (`_SI = B, A + _SI`): Borland saves SI and indexes through BX;
    Delphi keeps the value in BX and indexes through DI. None unless SI only holds values."""
    kept = set()  # the constant factor or divisor of System's LongInt routines stays in BX:CX
    for i, x in enumerate(lines):
        if (q := _m.parse(x)) and q[0] == "call" and q[1][0].split()[-1].startswith("F_L"):
            k = i - 1
            while k >= 0 and (r := _m.parse(lines[k])) and (r == ("xor", ["bx", "bx"]) or r[0] == "mov" and r[1][0] in ("bx", "cx")
                                                         and re.fullmatch(r"-?\d+", r[1][1])):
                k -= 1
            if any((_m.parse(y) or ("", [""]))[1][0] == "bx" for y in lines[k + 1:i]):
                kept.update(lines[k + 1:i + 1])
    code = "\n".join(x for x in lines if _m.parse(x) and x not in kept)
    if lines.count("\tpush\tsi") != 1 or lines.count("\tpop\tsi") != 1 or not any(re.match(r"\tmov\tsi,", x) for x in lines) \
            or re.search(r"\b(di|bl|bh|xlat)\b|\[(?!bx\+si)[^\]]*si|F_L", code):
        return None
    if "[bx+si" in code:
        if (split := _add_si(lines)) is None:
            return None
        lines = split
    if any(a == "\tmov\tsi,ax" and b.startswith("\tshl\tax,") for a, b in zip(lines, lines[1:])):
        return None  # scratch of a multiplication by shifts
    out = [x for x in lines if x not in ("\tpush\tsi", "\tpop\tsi")]
    out = [re.sub(r"\bsi\b", "bx", re.sub(r"\bbx\b", "di", x)) if _m.parse(x) and x not in kept else x for x in out]
    for i, x in enumerate(out):  # a byte: BL. Borland's listing names SI's low half as a backquote and byte 16
        at = max((k for k in range(i) if out[k] == "\tmov\tbx,ax"), default=None)
        if x.endswith(",`\x10") and at is not None and not any(re.search(r"\bb[xlh]\b", y) for y in out[at + 1:i]):
            out[at], out[i] = "\tmov\tbl,al", x[:-2] + "bl"
    return out


def kept_bx(lines: list[str]) -> set[int]:
    """The lines where BX is no address, which Delphi keeps in BX."""
    keep = set()  # BX as a register argument (System's LongInt divide takes BX:CX) stays BX
    for k, x in enumerate(lines):
        q = _m.parse(x)
        if q and q[0] in ("mov", "xor") and q[1][0] == "bx":
            nxt = next((r for r in map(_m.parse, lines[k + 1:]) if r and (r[0] == "call" or "bx" in _m.regs_in(" ".join(r[1])))), None)
            if nxt and nxt[0] == "call" and "bx" not in _m.regs_in(" ".join(nxt[1])):
                keep.add(k)
        if q and q[0] == "mov" and q[1][0] == "bx" and (q[1][1] == "ax" or "[bx" in q[1][1]):  # a value, not an address
            use = next((j for j in range(k + 1, len(lines)) if (r := _m.parse(lines[j])) and "bx" in _m.regs_in(" ".join(r[1]))), None)
            if use is not None and _m._must_parse(lines[use])[1][1:] == ["bx"]:
                keep |= {k, use}
    return keep


def rename_bx(lines: list[str]) -> list[str]:
    """BX -> DI when the procedure never uses DI, BL, BH, XLAT or a BX+index address."""
    if (renamed := value_in_si(lines)) is not None:
        return renamed
    text = "\n".join(x for x in lines if _m.parse(x))
    text = re.sub(r"\tmov\tdi,word ptr \[bp\+\d+\]\n\tadd\tdi,\d+\n\tpush\tss\n\tpush\tdi", "", text)  # enclosing_local
    if re.search(r"\b(di|bl|bh|xlat)\b|\[bx\+(si|di)", text):
        return lines
    if "\tmov\tcx,ax\n\tmov\tbx,dx" in text:
        return lines  # a LongInt held in CX:BX
    if "SYSLONGTOREAL" in text:
        return lines  # a Real's middle word
    keep = kept_bx(lines)
    return [x if not _m.parse(x) else re.sub(r"\[bx\b", "[di", x) if k in keep else re.sub(r"\bbx\b", "di", x)
            for k, x in enumerate(lines)]


def first_field(lines: list[str]) -> list[str]:
    """The first field of a record whose pointer BX already holds: Borland saves ES and reloads the pointer in SI, the
    offset being 0; Delphi reads it through the held pointer."""
    out = list(lines)
    i = 0
    while i + 4 < len(out):
        i += 1
        held = _m.parse(out[i - 1])
        if _m.parse(out[i]) != ("push", ["es"]) or not held or held[0] != "les" or held[1][0] not in ("bx", "di"):
            continue
        end = next((k for k in range(i + 1, min(i + 6, len(out))) if _m.parse(out[k]) == ("pop", ["es"])), None)
        load = out[i - 1].replace(f"\t{held[1][0]},", "\tsi,")
        if end is None or load not in out[i + 1:end] or any(
                (r := _m.parse(x)) is None or r[0] in ("call", "push") or held[1][0] in _m.regs_in(" ".join(r[1])) for x in out[i + 1:end]):
            continue
        out[i:end + 1] = [x.replace("es:[si]", f"es:[{held[1][0]}]") for x in out[i + 1:end] if x != load]
    if len(out) < len(lines) and not any("si" in _m.regs_in(x) for x in out if _m.parse(x) and _m.parse(x) not in (("push", ["si"]), ("pop", ["si"]))):
        out = [x for x in out if _m.parse(x) not in (("push", ["si"]), ("pop", ["si"]))]
    return out


def field_index_first(lines: list[str]) -> list[str]:
    """`P^.Table^[I]`: Borland loads I after P or after the table's address; Delphi loads it before it follows the pointers."""
    out = list(lines)
    for i in range(len(out) - 3):
        w = _m._parse_all(out[i:i + 4])
        if not w or w[0][0] != "les" or w[0][1][0] != "di" or w[3] != ("add", ["di", "ax"]):
            continue
        table, index = (1, 2) if w[1][0] == "les" else (2, 1)
        if w[table][0] == "les" and w[table][1][0] == "di" and "es:[di" in w[table][1][1] and w[index][0] in ("mov", "imul") \
                and w[index][1][0] == "ax" and not _m.regs_in(" ".join([w[0][1][1], *w[index][1][1:]])) - {"bp"}:
            out[i:i + 3] = [out[i + index], out[i], out[i + table]]
    return out


def _frame_element(out: list[str], i: int) -> tuple[int, list[str], int] | None:
    """The address of a frame array element, left in BX by Borland: (next line, Delphi's code for the index in DI, the
    array's offset below BP). The scaled byte index is alone or, in a two-dimensional array, added to a row of n bytes."""
    text = "\n".join(out[i:i + 11]) + "\n"
    byte = r"\tmov\t{0}l,(byte ptr \[bp-\d+\])\n(\tcbw\t?|\t(?:xor\t{0}h,{0}h|mov\t{0}h,0))\n"
    base = r"\tlea\t(\w\w),word ptr \[bp-(\d+)\]\n"
    in_ax = base + r"\tadd\tax,\{0}\n\tmov\tbx,ax\n"

    def load(cell: str, widen: str) -> list[str]:
        return [f"\tmov\tal,{cell}", "\tcbw" if "cbw" in widen else "\txor\tah,ah"]

    if m := re.match(byte.format("a") + r"\tshl\tax,(\d)\n" + in_ax.format(4), text):
        cell, widen, shift, _, offset = m.groups()
        code = [*load(cell, widen), "\tmov\tdi,ax", f"\tshl\tdi,{shift}"]
    elif m := re.match(byte.format("b") + r"\tshl\tbx,(\d)\n" + base + r"\tadd\tbx,\4\n", text):
        cell, widen, shift, _, offset = m.groups()
        code = [*load(cell, widen), "\tmov\tdi,ax", f"\tshl\tdi,{shift}"]
    elif m := re.match(byte.format("a") + r"\timul\tax,ax,(\d+)\n" + in_ax.format(4), text):
        cell, widen, size, _, offset = m.groups()
        code = [*load(cell, widen), f"\timul\tdi,ax,{size}"]
    elif m := re.match(byte.format("a") + r"\timul\tax,ax,(\d+)\n\tmov\t([bd])l,(byte ptr \[bp-\d+\])\n\tmov\t\4h,0\n"
                       r"\tshl\t\4x,(\d)\n\tadd\tax,\4x\n" + in_ax.format(7), text):
        cell, widen, size, _, column, shift, _, offset = m.groups()
        code = [f"\tmov\tal,{column}", "\txor\tah,ah", f"\tshl\tax,{shift}", "\tmov\tdx,ax",
                *load(cell, widen), f"\timul\tdi,ax,{size}", "\tadd\tdi,dx"]
    else:
        return None
    return i + m.group(0).count("\n"), code, int(offset)


def element_index_order(lines: list[str]) -> list[str]:
    """`P^.Rows[I].Items[J]` through ES:DI: Borland adds the scaled I, then the scaled J; Delphi computes J first, into DX."""
    out = list(lines)
    i = 0
    while i < len(out) - 5:
        q = [_m.parse(out[i]), _m.parse(out[i + 1])]
        if q == [q[0], ("add", ["di", "ax"])] and q[0] and q[0][0] == "les" and q[0][1][0] == "di":
            start = i
            while start and (r := _m.parse(out[start - 1])) and r[0] in ("mov", "xor", "cbw", "imul", "shl", "sub", "dec", "inc") \
                    and all(_m.regs_in(x) <= {"ax", "bp"} for x in r[1]):
                start -= 1
            while start < i and not ((r := _m.parse(out[start])) and r[0] == "mov" and r[1][0] in ("ax", "al")):
                start += 1
            end = i + 2
            while (r := _m.parse(out[end])) and r[0] in ("mov", "xor", "cbw", "imul", "shl", "sub", "dec", "inc") \
                    and all(_m.regs_in(x) <= {"ax", "bp"} for x in r[1]) and not (r[0] == "mov" and _m.is_mem(r[1][0])):
                end += 1
            first = _m.parse(out[i + 2])
            outer = out[start:i]
            if start < i and end > i + 2 and _m.parse(out[end]) == ("add", ["di", "ax"]) and first and first[0] == "mov" and first[1][0] in ("ax", "al") \
                    and any((r := _m.parse(x)) and r[0] == "imul" for x in outer) and _m.dead(out, end + 1, {"ax", "dx"}):
                out[start:end + 1] = out[i + 2:end] + ["\tmov\tdx,ax"] + outer + [out[i], out[i + 1], "\tadd\tdi,dx"]
                i = end
        i += 1
    return out


def frame_array_sum(lines: list[str]) -> list[str]:
    """`A[I] := B[I] + C[I]` on LongInt arrays in the frame (`LONG_SUM`): Borland forms each address in BX and spills the
    right operand, Delphi indexes `[bp+di-n]` and holds the right operand, then the sum, in BX:CX."""
    out = list(lines)
    i = 0
    while i < len(out):
        right = _frame_element(out, i)
        if right and out[right[0]:right[0] + 2] == ["\tpush\tword ptr ss:[bx+2]", "\tpush\tword ptr ss:[bx]"] \
                and (left := _frame_element(out, right[0] + 2)):
            j = left[0]
            total = ["\tmov\tax,word ptr ss:[bx]", "\tmov\tdx,word ptr ss:[bx+2]", "\tpop\tcx", "\tpop\tbx",
                     "\tadd\tax,cx", "\tadc\tdx,bx"]
            if out[j:j + 6] == total:
                j += 6
                spilled = out[j] == "\tpush\tax"
                target = _frame_element(out, j + spilled)
                store = ["\tmov\tword ptr ss:[bx+2],dx", "\tpop\tax", "\tmov\tword ptr ss:[bx],ax"] if spilled else \
                    ["\tmov\tword ptr ss:[bx],ax", "\tmov\tword ptr ss:[bx+2],dx"]
                if target and out[target[0]:target[0] + len(store)] == store \
                        and _m.dead(out, target[0] + len(store), {"ax", "bx", "cx", "dx", "di"}):
                    def at(n: int) -> list[str]:
                        return [f"word ptr [bp+di-{n}]", f"word ptr [bp+di-{n - 2}]"]
                    (r0, r1), (l0, l1), (t0, t1) = at(right[2]), at(left[2]), at(target[2])
                    code = [*right[1], f"\tmov\tcx,{r0}", f"\tmov\tbx,{r1}", *left[1], f"\tmov\tax,{l0}", f"\tmov\tdx,{l1}",
                            "\tadd\tax,cx", "\tadc\tdx,bx", "\tmov\tcx,ax", "\tmov\tbx,dx",
                            *target[1], f"\tmov\t{t0},cx", f"\tmov\t{t1},bx"]
                    out[i:target[0] + len(store)] = code
                    i += len(code)
                    continue
        i += 1
    return out


def byte_indexed_sum_marked(lines: list[str]) -> list[str]:
    """The byte index Borland loads into BL while a sum waits in DX:AX, written `mov bx,byte ptr M` (no real instruction)
    so that BX can become DI; `byte_indexed_sum` expands it."""
    out: list[str] = []
    for x in lines:
        out.append(x)
        w = _m._parse_all(out[-2:])
        if w and len(w) == 2 and w[1] == ("mov", ["bh", "0"]) and w[0][0] == "mov" and w[0][1][0] == "bl" \
                and w[0][1][1].startswith("byte ptr es:["):
            out[-2:] = [f"\tmov\tbx,{w[0][1][1]}"]
    return out


BYTE_INDEXED_SUM = re.compile(
    r"\tpush\tdx\n\tpush\tax\n"
    r"(?P<node>\tles\tdi,dword ptr \[bp-\d+\]\n)\tmov\tal,(?P<index>byte ptr es:\[di(?:\+\d+)?\])\n\t(?:mov\tah,0|xor\tah,ah)\n"
    r"\tshl\tax,2\n\tlea\tdx,word ptr \[bp-(?P<array>\d+)\]\n\tadd\tax,dx\n\tmov\tdi,ax\n"
    r"\tpush\tword ptr ss:\[di\+2\]\n\tpush\tword ptr ss:\[di\]\n(?:\tpush\tcs\n)?\tcall\tfar ptr LONG_SUM\n"
    r"(?P=node)\tmov\tdi,(?P=index)\n\tshl\tdi,2\n\tlea\tcx,word ptr \[bp-(?P=array)\]\n\tadd\tdi,cx\n"
    r"\tmov\tword ptr ss:\[di\],ax\n\tmov\tword ptr ss:\[di\+2\],dx\n")


def byte_indexed_sum(lines: list[str]) -> list[str]:
    """`A[P^.I] := A[P^.I] + X` (`LONG_SUM(X, A[P^.I])`), a LongInt array in the frame indexed by a Byte field: Delphi holds
    X, then the sum, in BX:CX and loads the index through AX for each access."""
    def expand(m: re.Match[str]) -> str:
        n = int(m["array"])
        index = f"{m['node']}\tmov\tal,{m['index']}\n\txor\tah,ah\n\tmov\tdi,ax\n\tshl\tdi,2\n"
        held = "\tmov\tcx,ax\n\tmov\tbx,dx\n"
        low, high = f"word ptr [bp+di-{n}]", f"word ptr [bp+di-{n - 2}]"
        return (f"{held}{index}\tmov\tax,{low}\n\tmov\tdx,{high}\n\tadd\tax,cx\n\tadc\tdx,bx\n{held}{index}"
                f"\tmov\t{low},cx\n\tmov\t{high},bx\n")

    def restore(m: re.Match[str]) -> str:
        reg, mem = m[1], m[2]
        if reg == "bx":
            return f"\tmov\tbl,{mem}\n\tmov\tbh,0\n"
        return f"\tpush\tax\n\tmov\tal,{mem}\n\tmov\tah,0\n\tmov\tdi,ax\n\tpop\tax\n"

    text = BYTE_INDEXED_SUM.sub(expand, "\n".join(lines) + "\n")
    text = re.sub(r"\tmov\t(bx|di),(byte ptr es:\[[^\]]+\])\n", restore, text)
    return text.split("\n")[:-1]


REPEAT_LIMIT = 8  # longest address computation `repeat_address` compares


def repeat_address(lines: list[str]) -> list[str]:
    """Drop repeated `with` ES:DI address computation separated only by pushes (must end in DI load and read only self-written regs and unchanged mem)."""
    out = list(lines)
    for i in range(len(out)):
        for n in range(REPEAT_LIMIT, 1, -1):
            run = out[i:i + n]
            ps = _m._parse_all(run)
            if len(run) < n or not ps or ps[-1][0] not in ("les", "mov") or ps[-1][1][0] != "di" \
                    or any(p[0] in ("call", "push", "pop") or p[0].startswith("j") for p in ps):
                continue
            j = i + n
            while j < len(out) and (pj := _m.parse(out[j])) and pj[0] == "push":
                j += 1
            if j > i + n and out[j:j + n] == run:
                return repeat_address(out[:j] + out[j + n:])
    return out


def enclosing_local(lines: list[str]) -> list[str]:
    """rtl.h's ENCLOSING_LOCAL as an argument: Borland pushes SS and forms the offset in AX (`push ss; mov ax,[bp+4];
    sub ax,N; push ax`), Delphi forms it in DI first and adds the negative offset as a word."""
    out: list[str] = []
    for x in lines:
        out.append(x)
        w = [_m.parse(y) for y in out[-4:]]
        if len(w) == 4 and w[3] == ("push", ["ax"]) and w[0] == ("push", ["ss"]) and w[2] and w[2][0] == "sub" and w[2][1][0] == "ax" \
                and w[1] and w[1][0] == "mov" and w[1][1][0] == "ax" and w[1][1][1].startswith("word ptr [bp+") and w[2][1][1].isdigit():
            out[-4:] = [f"\tmov\tdi,{w[1][1][1]}", f"\tadd\tdi,{0x10000 - int(w[2][1][1])}", "\tpush\tss", "\tpush\tdi"]
    return out


def enclosing_frame_kept(lines: list[str]) -> list[str]:
    """An enclosing routine's frame pointer (`mov di,[bp+4]`, then `mov di,ss:[di+4]` for each level) loaded again while
    DI holds it, past stores and jumps not taken: Delphi uses DI as it is. A chain it starts again from [bp+4], even
    where DI holds that."""
    out: list[str] = []
    held: list[str] = []
    first = "\tmov\tdi,word ptr [bp+4]"
    if first not in lines:
        return lines
    referenced: set[str] = set()
    for line in lines:
        if not _m.LABEL.match(line) and (p := _m.parse(line)):
            for op in p[1]:
                referenced.update(re.findall(r"[@\w]+", op))
    i = 0
    while i < len(lines):
        chain = []
        while (q := _m.parse(lines[i + len(chain)]) if i + len(chain) < len(lines) else None) and q[0] == "mov" and q[1][0] == "di" \
                and (re.fullmatch(r"word ptr ss:\[di\+\d+\]", q[1][1]) if chain else q[1][1] == "word ptr [bp+4]"):
            chain.append(lines[i + len(chain)])
        if chain:
            if chain != held:
                out += chain
            held = chain if len(chain) > 1 else []
            i += len(chain)
            continue
        q = _m.parse(lines[i])
        if q and q[0] == "mov" and q[1][0] == "di" and re.fullmatch(r"word ptr ss:\[di\+\d+\]", q[1][1]):
            before = next((r for x in reversed(out) if (r := _m.parse(x)) and r[1] and r[1][0] == "di"), None)
            if before == ("mov", ["di", "word ptr [bp+4]"]):
                out.append(first)
        if held and (m := _m.LABEL.match(lines[i])) and m.group(1) not in referenced:
            out.append(lines[i])  # no jump comes here
            i += 1
            continue
        if not q or q[0] in {"call", "ret", "retf", "jmp"} | _m.IMPLICIT or q[1] and q[0] not in ("push", "cmp", "test") and "di" in _m.regs_in(q[1][0]) and not _m.is_mem(q[1][0]):
            held = []
        out.append(lines[i])
        i += 1
    return out


def enclosing_frame_passed(lines: list[str]) -> list[str]:
    """A nested routine hands its own enclosing frame on (`push word ptr [bp+4]`, the last argument) to a routine beside
    it or to itself: Delphi pushes it from DI, loaded unless DI still holds it."""
    out: list[str] = []
    for i, x in enumerate(lines):
        call = _m.parse(lines[i + 1]) if i + 1 < len(lines) else None
        if call == ("push", ["cs"]):
            call = _m.parse(lines[i + 2])
        if _m.parse(x) != ("push", ["word ptr [bp+4]"]) or not call or call[0] != "call" \
                or call[1][0].split()[-1].upper()[:_m.IDENT] not in _m.ENCLOSED_CALLEES:
            out.append(x)
            continue
        load = "\tmov\tdi,word ptr [bp+4]"
        for y in reversed(out):
            q = _m.parse(y)
            if y == load:
                break
            if _m.LABEL.match(y) or q and (q[0] in {"call", "jmp"} | _m.IMPLICIT or q[1] and "di" in _m.regs_in(q[1][0]) and not _m.is_mem(q[1][0])):
                out.append(load)
                break
        else:
            out.append(load)
        out.append("\tpush\tdi")
    return out


def enclosing_operand_last(lines: list[str]) -> list[str]:
    """`X + V`, X in the frame and V in an enclosing one: Borland loads the frame pointer before X, Delphi before V."""
    out = list(lines)
    for i in range(1, len(out) - 1):
        load, add = _m.parse(out[i]), _m.parse(out[i + 1])
        if load and add and load[0] == "mov" and load[1][0] == "ax" and re.fullmatch(r"word ptr \[bp[+-]\d+\]", load[1][1]) \
                and add[0] == "add" and add[1][0] == "ax" and re.fullmatch(r"word ptr ss:\[di[+-]\d+\]", add[1][1]):
            k = i
            while re.fullmatch(r"\tmov\tdi,word ptr (ss:\[di\+\d+\]|\[bp\+4\])", out[k - 1]):
                k -= 1
                if "[bp" in out[k]:
                    out.insert(k, out.pop(i))
                    break
    return out


def enclosing_long_add(lines: list[str]) -> list[str]:
    """`P^ := P^ + V` on a LongInt through a pointer of an enclosing frame: Borland follows the frame pointers to P again
    before it stores the sum; Delphi keeps ES:DI and has the low word in AX, also for a LongInt in the enclosing frame."""
    cell = r"word ptr ss:\[di[+-]\d+\]"
    text = re.sub(rf"(\tmov\tdi,word ptr \[bp\+4\]\n)\tmov\tdx,({cell})\n\tmov\tax,({cell})\n\tadd\tdx,(.*)\n\tadc\tax,(.*)\n"
                  r"(?:\1)?\tmov\t\2,dx\n\tmov\t\3,ax(?=\n)",
                  r"\1\tmov\tax,\2\n\tmov\tdx,\3\n\tadd\tax,\4\n\tadc\tdx,\5\n\tmov\t\2,ax\n\tmov\t\3,dx", "\n".join(lines))
    out = text.split("\n")
    i = 0
    while i < len(out):
        if out[i] != "\tmov\tdi,word ptr [bp+4]":
            i += 1
            continue
        k = i + 1
        while k < len(out) and re.fullmatch(r"\tmov\tdi,word ptr ss:\[di\+\d+\]", out[k]):
            k += 1
        n = k + 1 - i
        w = _m._parse_all(out[k:k + 5])
        if k + 2 * n + 7 > len(out) + n or not w or not re.fullmatch(r"\tles\tdi,dword ptr ss:\[di[+-]\d+\]", out[k]) \
                or [x[0] for x in w[1:]] != ["mov", "mov", "add", "adc"] or out[k + 5:k + 5 + n] != out[i:k + 1] \
                or out[k + 1:k + 3] != ["\tmov\tdx,word ptr es:[di]", "\tmov\tax,word ptr es:[di+2]"] \
                or out[k + 5 + n:k + 7 + n] != ["\tmov\tword ptr es:[di],dx", "\tmov\tword ptr es:[di+2],ax"]:
            i += 1
            continue
        out[k + 1:k + 7 + n] = ["\tmov\tax,word ptr es:[di]", "\tmov\tdx,word ptr es:[di+2]", f"\tadd\tax,{w[3][1][1]}",
                                f"\tadc\tdx,{w[4][1][1]}", "\tmov\tword ptr es:[di],ax", "\tmov\tword ptr es:[di+2],dx"]
        i = k + 7
    return out


def enclosing_compare_order(lines: list[str]) -> list[str]:
    """`N <= P^`, N in the frame and P in an enclosing one: Borland loads P^ and turns the comparison round, Delphi loads N."""
    text = "\n".join(lines)
    turned = {"jb": "ja", "jae": "jbe", "jl": "jg", "jge": "jle", "ja": "jb", "jbe": "jae", "jg": "jl", "jle": "jge"}
    return re.sub(r"(\tmov\tdi,word ptr \[bp\+4\]\n(?:\tmov\tdi,word ptr ss:\[di\+\d+\]\n)*\tles\tdi,dword ptr ss:\[di[+-]\d+\]\n)"
                  r"\tmov\tax,(word ptr es:\[di(?:\+\d+)?\])\n\tcmp\tax,(word ptr \[bp[+-]\d+\])\n\t(ja|jb|jae|jbe|jl|jge|jg|jle)\t",
                  lambda m: f"\tmov\tax,{m[3]}\n{m[1]}\tcmp\tax,{m[2]}\n\t{turned[m[4]]}\t", text).split("\n")


def enclosing_self_reload(lines: list[str]) -> list[str]:
    """The enclosing method's Self loaded again (`mov bx,[bp+4]; les bx,ss:[bx+6]`) while ES:BX still holds it."""
    out: list[str] = []
    for x in lines:
        out.append(x)
        pair = out[-2:]
        if not re.fullmatch(r"\tles\tbx,dword ptr ss:\[bx\+\d+\]", x) or len(pair) < 2 \
                or not re.fullmatch(r"\tmov\tbx,word ptr \[bp\+\d+\]", pair[0]):
            continue
        for k in range(len(out) - 3, 0, -1):
            if out[k - 1:k + 1] == pair:
                del out[-2:]
                break
            r = _m.parse(out[k])
            if _m.LABEL.match(out[k]) or r and (r[0] not in {"mov", "shl", "xor", "add"} or not r[1] or r[1][0] in {"bx", "es"} or r[1][0].endswith("]")):
                break
    return out


def row_pointer_element(lines: list[str]) -> list[str]:
    """`T[i][j]` of 256-byte strings as an argument, T an array of far pointers: Borland loads the pointer's halves
    apart (`mov bx,i; shl bx,2; mov ax,T[bx]; mov dx,j; shl dx,8; add ax,dx; push T[bx+2]; push ax`), Delphi forms the
    row's offset first and then the address."""
    out: list[str] = []
    for x in lines:
        out.append(x)
        w = _m._parse_all(out[-8:])
        if not w or len(w) < 8 or [q[0] for q in w] != ["mov", "shl", "mov", "mov", "shl", "add", "push", "push"]:
            continue
        table = re.fullmatch(r"word ptr (DGROUP:\w+)\[bx\]", w[2][1][1])
        if table and w[0][1][0] == "bx" and w[1][1] == ["bx", "2"] and w[2][1][0] == "ax" and w[3][1][0] == "dx" and w[4][1] == ["dx", "8"] \
                and w[5][1] == ["ax", "dx"] and w[6][1] == [f"word ptr {table[1]}[bx+2]"] and w[7][1] == ["ax"]:
            out[-8:] = [f"\tmov\tax,{w[3][1][1]}", "\tshl\tax,8", f"\tmov\tbx,{w[0][1][1]}", "\tshl\tbx,2",
                        f"\tles\tbx,dword ptr {table[1]}[bx]", "\tadd\tbx,ax", "\tpush\tes", "\tpush\tbx"]  # DI by rename_bx
    return out


def pointer_table_character(lines: list[str]) -> list[str]:
    """`T[X mod n]^[Y div m][K]`, T an array of far pointers to tables of 256-byte strings: Borland loads the pointer
    first, Delphi pushes K, keeps the row's offset in BX and loads the pointer last."""
    for i, x in enumerate(lines):
        table = re.fullmatch(r"\tles\tbx,dword ptr (DGROUP:\w+)\[bx\]", x)
        head = [_m.parse(y) for y in lines[max(i - 5, 0):i]]
        if not table or head[1:] != [("cwd", []), ("idiv", ["bx"]), ("shl", ["dx", "2"]), ("mov", ["bx", "dx"])] \
                or not (head[0] and head[0][0] == "mov" and head[0][1][0] == "bx"):
            continue
        start = next((k for k in range(i - 6, -1, -1) if lines[k].startswith("\tmov\tax,word ptr [bp")), None)
        end = next((k for k in range(i, len(lines)) if lines[k] == "\tpop\tes"), None)
        if start is None or end is None or [_m.parse(y) for y in lines[end - 3:end - 1]] != [("shl", ["ax", "8"]), ("add", ["bx", "ax"])] \
                or not (inner := _m.parse(lines[end - 1])) or inner[0] != "add" or not _m.is_mem(inner[1][1]):
            continue
        row = [re.sub(r"\bsi\b", "bx", y) for y in lines[i + 1:end - 3] if y != "\tpush\tes"]
        if [(py := _m.parse(y)) and py[0] for y in row[-3:]] != ["mov", "cwd", "idiv"]:
            continue
        row[-3:] = [row[-2], row[-3], row[-1]]
        out = [*lines[:start], f"\tpush\t{inner[1][1]}", *row, "\tshl\tax,8", "\tmov\tsi,ax", *lines[start:i - 5],  # BX by value_in_si
               "\tcwd\t", f"\tmov\tcx,{head[0][1][1]}", "\tidiv\tcx", "\txchg\tdx,ax", "\tmov\tbx,ax", "\tshl\tbx,2", x,
               "\tadd\tbx,si", "\tpop\tax", "\tadd\tbx,ax", *lines[end + 1:]]
        return pointer_table_character(out)
    return lines


def far_table_2d(lines: list[str]) -> list[str]:
    """Rewrite 2D far-global `T^[i, j]` address push to keep inner product in DX, outer in AX, and form `les di, G; add di, ax; add di, dx; [add di, imm16;] push es; push di`."""
    out = list(lines)
    for i in range(len(out) - 6):
        r = _m._parse_all(out[i:i + 5])
        if r and [x[0] for x in r] == ["imul", "imul", "les", "add", "add"] and r[0][1][0] == "ax" \
                and r[0][1][1].startswith("ax,") and r[1][1][0] == "dx" and r[2][1][0] == "di" \
                and r[3][1] == ["di", "dx"] and r[4][1] == ["di", "ax"] and _m.dead(out, i + 5, {"ax", "dx"}):
            # the same index already formed in ES:DI: only the register roles differ
            return far_table_2d(out[:i] + [out[i], "\tmov\tdx,ax", f"\timul\tax,{r[1][1][1]}", out[i + 2],
                                           "\tadd\tdi,ax", "\tadd\tdi,dx"] + out[i + 5:])
        if r and [x[0] for x in r[:4]] in (["imul", "mov", s, "imul"] for s in ("inc", "dec")) and r[0][1][0] == "ax" \
                and r[1][1][0] == r[2][1][0] == r[3][1][0] == "dx" and r[3][1][1].startswith("dx,") and _m.is_mem(r[1][1][1]) \
                and r[4][0] == "mov" and r[4][1][0] == "di" and [_m.parse(x) for x in out[i + 5:i + 7]] == [("add", ["di", "dx"]), ("add", ["di", "ax"])]:
            seg = next((k for k in range(i + 7, len(out)) if (p := _m.parse(out[k])) and p[0] != "add"), None)
            if seg is not None and seg + 1 < len(out) and _m.parse(out[seg]) == ("push", [r[4][1][1] + "+2"]) \
                    and _m.parse(out[seg + 1]) == ("push", ["di"]) and _m.dead(out, seg + 2, {"ax", "dx", "es"}):
                adds_lines = out[i + 7:seg]
                if all((pa := _m.parse(x)) and pa[0] == "add" and pa[1][0] == "di" and re.fullmatch(r"-?\d+", pa[1][1]) for x in adds_lines):
                    k_val = sum(int(_m._must_parse(x)[1][1]) for x in adds_lines) & 0xFFFF if adds_lines else 0
                    add = [f"\tdb\t81h,0C7h,{k_val & 0xFF},{k_val >> 8}"] if adds_lines else []
                    return far_table_2d(out[:i + 1] + ["\tmov\tdx,ax", f"\tmov\tax,{r[1][1][1]}", f"\t{r[2][0]}\tax",
                                                       f"\timul\tax,{'ax' + r[3][1][1][2:]}", f"\tles\tdi,d{r[4][1][1]}", "\tadd\tdi,ax",
                                                       "\tadd\tdi,dx", *add, "\tpush\tes", "\tpush\tdi"] + out[seg + 2:])
        q7 = _m._parse_all(out[i:i + 7])
        if not q7 or len(q7) < 7:
            continue
        k = None
        if q7[5][0] == "add" and q7[5][1][0] == "di" and re.fullmatch(r"\d+", q7[5][1][1]):
            q8 = _m._parse_all(out[i:i + 8])
            if not q8 or len(q8) < 8:
                continue
            k = int(q7[5][1][1])
            q7 = q8[:5] + q8[6:]
        if [x[0] for x in q7] != ["imul", "imul", "mov", "add", "add", "push", "push"]:
            continue
        inner, outer, load, a, b, seg, off = q7
        g = load[1][1]
        n = 8 if k is not None else 7
        if inner[1][0] == "ax" and inner[1][1].startswith("ax,") and outer[1][0] == "dx" and load[1][0] == "di" \
                and a[1] == ["di", "dx"] and b[1] == ["di", "ax"] and off[1] == ["di"] and seg[1][0] == g + "+2" \
                and _m.dead(out, i + n, {"ax", "dx"}):
            add = [f"\tdb\t81h,0C7h,{k & 0xFF},{k >> 8}"] if k is not None else []  # Delphi's imm16 `add di, k`
            return far_table_2d(out[:i] + [out[i], "\tmov\tdx,ax", f"\timul\tax,{outer[1][1]}",
                                           f"\tles\tdi,d{g}", "\tadd\tdi,ax", "\tadd\tdi,dx"] + add
                                + ["\tpush\tes", "\tpush\tdi"] + out[i + n:])
    return out


def column_first(body: list[str]) -> list[str]:
    """`Map[X][Y]` with a computed Y: Borland forms the row address, then computes Y in AX and adds it; Delphi computes
    Y first and keeps it in DX, or in BX when the row's own computation divides."""
    out = list(body)
    for i in range(3, len(out)):
        q = _m.parse(out[i])
        if not (q and q[0] == "add" and q[1][0] in ("bx", "di") and q[1][1] == "ax" and _m.dead(out, i + 1, {"ax", "dx"})):
            continue
        r = q[1][0]
        k = i - 1
        while k > 1 and (p := _m.parse(out[k])) and p != ("add", [r, "ax"]) and p[0] in COLUMN_OPS and not {r, "es"} & _m.regs_in(out[k]):
            k -= 1
        les = _m.parse(out[k - 1])
        if k == i - 1 or _m.parse(out[k]) != ("add", [r, "ax"]) or not (les and les[0] == "les" and les[1][0] == r):
            continue
        start = k - 2
        while start >= 0 and (p := _m.parse(out[start])) and p[0] in COLUMN_OPS and not {r, "es"} & _m.regs_in(out[start]) \
                and not (p[0] in ("mov", "imul") and p[1][0] in ("ax", "al") and "ax" not in _m.regs_in(p[1][1])):
            start -= 1
        first = _m.parse(out[start]) if start >= 0 else None
        if not (first and first[0] in ("mov", "imul") and first[1][0] in ("ax", "al")):
            continue
        row, column = out[start:k], out[k + 1:i]
        if not any((p := _m.parse(x)) and p[0] == "imul" for x in row):
            continue
        keep = "bx" if any((px := _m.parse(x)) and px[0] in ("cwd", "idiv") for x in row) else "dx"
        base = "di" if keep == "bx" else r
        after = [re.sub(rf"\b{r}\b", base, x) for x in out[i + 1:i + 2]] if base != r else out[i + 1:i + 2]
        out[start:i + 2] = column + [f"\tmov\t{keep},ax"] + [re.sub(rf"\b{r}\b", base, x) for x in row] \
            + [f"\tadd\t{base},ax", f"\tadd\t{base},{keep}"] + after
    return out


COLUMN_OPS = {"mov", "xor", "shl", "shr", "sar", "sub", "add", "inc", "dec", "cwd", "idiv", "imul"}
