"""Pointer, `with`, ES:DI reload, and far-argument lowering rules for `asmopt`."""

from __future__ import annotations

import re

import pas2bcc.asmopt as _m


def code_literal(lines: list[str]) -> list[str]:
    """A far pointer to a string constant in the code segment, written in C as
    `((unsigned long)_CS << 16) | K`: Borland's `xor ax, ax; or ax, K; push cs; push ax` -> Delphi's
    `mov di, K; push cs; push di` where AX and DI are dead."""
    out = list(lines)
    i = 0
    while i + 4 <= len(out):
        q = _m._parse_all(out[i:i + 4])
        if q and q[0] == ("xor", ["ax", "ax"]) and q[1][0] == "or" and q[1][1][0] == "ax" \
                and re.fullmatch(r"-?\d+", q[1][1][1]) and q[2] == ("push", ["cs"]) and q[3] == ("push", ["ax"]) \
                and _m.dead(out, i + 4, {"ax", "di"}):
            out[i:i + 4] = [f"\tmov\tdi,{int(q[1][1][1]) & 0xFFFF}", "\tpush\tcs", "\tpush\tdi"]
        q = _m._parse_all(out[i:i + 6])  # without -O nothing is folded
        if q and len(q) == 6 and q[0] == ("mov", ["ax", "cs"]) and q[1] == ("xor", ["dx", "dx"]) and q[2][0] == "or" \
                and q[2][1][0] == "dx" and re.fullmatch(r"-?\d+", q[2][1][1]) and q[3] == ("or", ["ax", "0"]) \
                and q[4:] == [("push", ["ax"]), ("push", ["dx"])] and _m.dead(out, i + 6, {"ax", "dx", "di"}):
            out[i:i + 6] = [f"\tmov\tdi,{int(q[2][1][1]) & 0xFFFF}", "\tpush\tcs", "\tpush\tdi"]
        i += 1
    return out


def far_global_index(lines: list[str]) -> list[str]:
    """Form `G^ + AX` (far global G) in ES:DI (`les di, G; add di, ax; ...`) when pushing or storing to a ptr local, if ES:DI free."""
    out = list(lines)
    for i in range(len(out) - 3):
        q = [_m.parse(x) for x in out[i:i + 5]] + [None] * 5
        if all(q[:4]) and q[0][0] == "mov" and q[0][1][0] == "dx" and (g := q[0][1][1]).startswith("word ptr DGROUP:") \
                and q[1] == ("add", ["dx", "ax"]) and q[2] == ("push", [f"{g}+2"]) and q[3] == ("push", ["dx"]) \
                and _m.dead(out, i + 4, {"dx", "ax"}) and _es_di_free(out, i + 4):
            out[i:i + 4] = [f"\tles\tdi,d{g}", "\tadd\tdi,ax", "\tpush\tes", "\tpush\tdi"]
        elif all(q[:5]) and q[0][0] == "mov" and q[0][1][0] == "di" and (g := q[0][1][1]).startswith("word ptr DGROUP:") \
                and q[1] == ("mov", ["dx", f"{g}+2"]) and q[2] == ("add", ["di", "ax"]) \
                and (s := re.fullmatch(r"word ptr \[bp-(\d+)\]", q[3][1][0])) and q[3] == ("mov", [q[3][1][0], "di"]) \
                and q[4] == ("mov", [f"word ptr [bp-{int(s.group(1)) - 2}]", "dx"]) and _m.dead(out, i + 5, {"dx"}):
            out[i:i + 5] = [f"\tles\tdi,d{g}", "\tadd\tdi,ax", out[i + 3], f"\tmov\t{q[4][1][0]},es"]
    return out


def unread_with(lines: list[str]) -> list[str]:
    """Rewrite `with G^[k]` DX:AX ptr-local spill/reload to ES:DI + imm16 add; drop spill if local is never read."""
    out = list(lines)
    formed: set[int] = set()
    i = 0
    while i + 5 < len(out):
        q = _m._parse_all(out[i:i + 6])
        i += 1
        if q and q[0][0] == q[1][0] == "mov" and q[0][1][0] == "dx" and (g := q[0][1][1]).startswith("word ptr DGROUP:") \
                and q[1][1] == ["ax", f"{g}+2"] and q[2][0] == "add" and q[2][1][0] == "dx" and re.fullmatch(r"\d+", q[2][1][1]) \
                and (s := re.fullmatch(r"word ptr \[bp-(\d+)\]", q[3][1][0])) and -int(s.group(1)) in _m.POINTERS \
                and q[3] == ("mov", [q[3][1][0], "dx"]) and q[4] == ("mov", [f"word ptr [bp-{int(s.group(1)) - 2}]", "ax"]) \
                and q[5] == ("les", ["di", f"dword ptr [bp-{s.group(1)}]"]) and _m.dead(out, i + 5, {"ax", "dx"}):
            k = int(q[2][1][1])
            formed.add(-int(s.group(1)))
            out[i - 1:i + 5] = [f"\tles\tdi,d{g}", f"\tdb\t81h,0C7h,{k & 0xFF},{k >> 8}",  # Delphi's imm16 `add di, k`
                            f"\tmov\t{q[3][1][0]},di", f"\tmov\t{q[4][1][0]},es"]
    for slot in formed:
        lo, hi = f"[bp{slot:+d}]", f"[bp{slot + 2:+d}]"
        reads = [x for x in out if (px := _m.parse(x)) and (
                 any(lo in op or hi in op for op in px[1][1:])
                 or (px[0] in ("push", "les", "cmp") and any(lo in op or hi in op for op in px[1])))]
        if not reads:
            out = [x for x in out if _m.parse(x) not in (("mov", [f"word ptr {lo}", "di"]), ("mov", [f"word ptr {hi}", "es"]))]
    return out


def with_reload(lines: list[str]) -> list[str]:
    """ES:DI still holds a `with` temporary (a frame pointer stored only from ES:DI) up to the next label or call,
    across a conditional jump too: Delphi does not load it again."""
    stores = [q[1] for x in lines if (q := _m.parse(x)) and q[0] == "mov"]
    temporaries = {to for to, *value in stores if value == ["di"]} - {to for to, *value in stores if value != ["di"]}
    out: list[str] = []
    held = None  # the frame slot ES:DI was loaded from or stored to
    for line in lines:
        q = _m.parse(line)
        if q is None:
            held = None if _m.LABEL.match(line) else held
        elif q[0] == "les" and q[1][0] == "di":
            slot = q[1][1].removeprefix("dword ptr ")
            if slot == held:
                continue
            held = slot if slot.startswith("[bp-") and f"word ptr {slot}" in temporaries else None
        elif q[0] == "mov" and q[1][1:] == ["es"] and out and (r := _m.parse(out[-1])) and r[0] == "mov" and r[1][1] == "di" \
                and (m := re.fullmatch(r"word ptr (\[bp-\d+\])", r[1][0])) and r[1][0] in temporaries:
            held = m.group(1)
        elif q[0] in ("call", "ret", "retf", "jmp", "pop", "les") or q[0] in _m.IMPLICIT - {"cwd", "cbw", "idiv", "div", "mul"} \
                or (q[0] == "db" and q[1] != ["1Bh", "0D3h"] and q[1][:2] != ["81h", "0E2h"]) \
                or q[1] and q[0] not in ("push", "cmp", "test") and q[1][0] in ("di", "es"):
            held = None
        elif held and q[0] == "mov" and (m := re.fullmatch(r"\[bp-(\d+)\]", held)) \
                and (held in q[1][0] or f"[bp-{int(m.group(1)) - 2}]" in q[1][0]):
            held = None
        out.append(line)
    return out


def class_reference(lines: list[str]) -> list[str]:
    """Rewrite `_VMT` far-ptr push `di/ax` -> `mov ax, offset X; mov dx, seg X; push dx; push ax` when AX/DX/DI dead (proc pointers keep DI/AX)."""
    out = list(lines)
    for i in range(len(out) - 3):
        q = _m._parse_all(out[i:i + 4])
        if q and q[0][0] == "mov" and q[0][1][0] == "di" and (m := re.fullmatch(r"offset (\w+_VMT)", q[0][1][1])) \
                and q[1] == ("mov", ["ax", f"seg {m.group(1)}"]) and q[2] == ("push", ["ax"]) \
                and q[3] == ("push", ["di"]) and _m.dead(out, i + 4, {"ax", "dx", "di"}):
            out[i:i + 4] = [f"\tmov\tax,offset {m.group(1)}", f"\tmov\tdx,seg {m.group(1)}", "\tpush\tdx", "\tpush\tax"]
    return out


def _may_alias(dest: str, src: str) -> bool:
    """True if storing to `dest` may overwrite `src`. Direct `[bp±n]` aliases overlapping frame slots; `ss:[r-n]` cannot alias `[bp+n]`; param slots `[bp+n]` are assumed unaliased by indirect stores; other stores may alias anything."""
    if dest == src:
        return True
    if d := re.search(r"(?:(byte|word|dword) ptr )?\[bp([+-]\d+)\]$", dest):
        # a frame slot aliases the frame slots its bytes overlap (`word ptr [bp-4]` is half of `dword ptr [bp-4]`)
        s = re.search(r"(?:(byte|word|dword) ptr )?\[bp([+-]\d+)\]$", src)
        if s is None:
            return False
        size = {"byte": 1, "word": 2, "dword": 4, None: 2}
        d0, s0 = int(d.group(2)), int(s.group(2))
        return d0 < s0 + size[s.group(1)] and s0 < d0 + size[d.group(1)]
    if re.search(r"(^|ptr )\[bp\+\d+\]$", src):
        return False
    return True


def _compared_al(out: list[str]) -> bool:
    """The last instruction written compares AL."""
    q = _m.parse(out[-1]) if out else None
    return bool(q) and (q[0] == "cmp" and q[1][0] == "al" or q == ("or", ["al", "al"]))


def reload_pass(lines: list[str], frame_only: bool = False) -> list[str]:
    """Drop a load whose value is still in the register; `frame_only` limits that to `[bp+n]` loads."""
    known: dict[str, tuple[str, str]] = {}  # reg -> (mnemonic, source operand)
    out: list[str] = []
    refs: dict[str, int] = {}  # label -> number of jumps naming it
    # a far pointer local tested for nil is a variable, not a `with` temporary: Delphi loads it at each use
    variables = {f"d{q[1][1]}" for x, y in zip(lines, lines[1:]) if (q := _m.parse(x)) and q[0] == "mov" and q[1][0] == "ax"
                 and (m := re.fullmatch(r"word ptr \[bp-(\d+)\]", q[1][1]))
                 and _m.parse(y) == ("or", ["ax", f"word ptr [bp-{int(m.group(1)) - 2}]"])}
    for x, y, z in zip(lines, lines[1:], lines[4:]):  # so is one that steps along its list
        if (m := re.fullmatch(r"\tles\t\w+,(dword ptr \[bp-\d+\])", x)) and "ptr es:[" in y and re.fullmatch(rf"\tmov\t{re.escape(m[1][1:])},[ad]x", z):
            variables.add(m[1])
    for line in lines:
        q = _m.parse(line)
        if q and q[0].startswith("j") and q[1]:
            refs[q[1][0].split()[-1]] = refs.get(q[1][0].split()[-1], 0) + 1
    seen: dict[str, list[dict[str, tuple[str, str]]]] = {}  # label -> known at each earlier jump to it
    falls = True  # control reaches the current line from the one before
    since_jump = 99  # instructions since the last jump
    case_arms: dict[str, dict[str, tuple[str, str]]] = {}  # label -> known at a `je` that tests AL/AX
    prev = None
    prev_load = None
    tested = False  # a `je` on AL led off to an empty `case` arm, and no label has come since
    for line in lines:
        p = _m.parse(line)
        if p and p[0] == "je" and prev in (("or", ["ax", "ax"]), ("or", ["al", "al"])) or \
                (p and p[0] == "je" and prev and prev[0] == "cmp" and prev[1][0] in ("al", "ax")):
            case_arms[p[1][0].split()[-1]] = {r: v for r, v in known.items() if v[0] == "les"}
        if p:
            prev = p
        m = _m.LABEL.match(line)
        leaves_empty = tested and p and p[0] == "jne" and _compared_al(out)
        tested = not m and (tested or bool(p) and p[0] == "je" and _compared_al(out))
        if m and falls and not refs.get(m.group(1), 0) and not m.group(1).startswith("@storetail@"):
            out.append(line)  # no jump comes here
            continue
        if m:
            arrivals = seen.get(m.group(1), [])
            if falls and refs.get(m.group(1), 0) == 1 and len(arrivals) == 1 and since_jump == 1:
                # `jcc L; <one instruction>; L:` inside an expression (a Boolean's `inc ax`): Delphi keeps
                # what holds on both paths; at statement joins it reloads
                known = {r: v for r, v in known.items() if all(a.get(r) == v for a in arrivals)}
            elif not falls and refs.get(m.group(1), 0) == 1 and m.group(1) in case_arms:
                known = dict(case_arms[m.group(1)])  # a `case` arm reached only by its compare: Delphi keeps ES:DI
            else:
                known.clear()
            out.append(line)
            continue
        if p:
            falls = p[0] not in ("jmp", "ret", "retf")
            since_jump += 1
            if p[0].startswith("j") and p[1] and not p[1][0].startswith(("word ptr", "dword ptr")):
                seen.setdefault(p[1][0].split()[-1], []).append(dict(known))
                since_jump = 0
                if leaves_empty:
                    known.clear()  # the second `case` arm: Delphi reloads, as after the first arm's own code
        if p and (p[0] in ("cwd", "cbw", "idiv", "div", "mul") or (p[0] == "imul" and len(p[1]) == 1)):
            for reg, (_, src) in list(known.items()):  # these write only AX and DX
                if _m.regs_in(reg + " " + src) & {"ax", "al", "ah", "dx", "dl", "dh"}:
                    del known[reg]
            out.append(line)
            continue
        if p and p[0] == "imul" and len(p[1]) == 2 and "," in p[1][1]:
            # `imul r, m, k` writes only r; Delphi still reloads plain values after it, but keeps ES:DI
            known = {r: v for r, v in known.items() if v[0] == "les" and r not in _m.regs_in(p[1][0])}
            out.append(line)
            continue
        if p and p[0] in {"call", "ret", "retf"} | _m.IMPLICIT:
            known.clear()
            out.append(line)
            continue
        if p is None:
            out.append(line)
            continue
        mnem, ops = p
        if mnem in ("add", "sub") and _m.is_mem(ops[0]) and ops[1] == "ax":
            known.pop("ax", None)  # `Inc(X, Y)` ends its statement
        if mnem in ("les", "mov") and len(ops) == 2 and ops[0] in _m.BYTE_PARTS and _m.is_mem(ops[1]) \
                and ops[0] not in _m.regs_in(ops[1]):
            if known.get(ops[0]) == (mnem, ops[1]) and not (_m.TYPECASTS and mnem == "les") and not (frame_only and "[bp+" not in ops[1]) and ops[1] not in variables:
                continue  # value already in the register
        dest = ops[0] if ops else ""
        written = set() if _m.is_mem(dest) or mnem == "push" else _m.regs_in(dest)
        if mnem == "les":
            written.add("es")
        if mnem == "pop":
            written |= _m.regs_in(dest)
        for reg, (kind, src) in list(known.items()):
            hit = reg in written or ("es" in written and (kind == "les" or "es:" in src)) \
                or bool(written & _m.regs_in(src)) or (reg in _m.regs_in(src) and written)
            if _m.is_mem(dest) and mnem not in ("cmp", "test", "push") and _may_alias(dest, src) \
                    and not (kind == "les" and "[bp-" in src and re.search(rf"es:\[{reg}\b", dest)):
                hit = True  # a store through the loaded pointer does not change the pointer
            if hit:
                del known[reg]
        if mnem in ("les", "mov") and len(ops) == 2 and ops[0] in _m.BYTE_PARTS and _m.is_mem(ops[1]) \
                and ops[0] not in _m.regs_in(ops[1]):
            known[ops[0]] = (mnem, ops[1])
        if mnem == "mov" and ops[1] == "ax" and re.fullmatch(r"word ptr \[bp-\d+\]", dest) and prev_load == ("mov", ["ax", known.get("ax", ("", ""))[1]]):
            known.pop("ax", None)  # `B := A` ends a statement: Delphi loads A again in the next
        q = _m.parse(out[-1]) if out else None
        if mnem == "mov" and q and q[0] == "mov" and {ops[1], q[1][1]} == {"ax", "dx"} and _m.is_mem(dest) \
                and (a := _m.split_disp(dest)) and (b := _m.split_disp(q[1][0])) and a[0] == b[0] and abs(a[1] - b[1]) == 2 \
                and (x := known.get("ax")) and (y := known.get("dx")) and (a := _m.split_disp(x[1])) and (b := _m.split_disp(y[1])) \
                and a[0] == b[0] and abs(a[1] - b[1]) == 2:
            known.pop("ax"), known.pop("dx")  # the same for a pointer or LongInt
        prev_load = p
        out.append(line)
    return out


def typecast_reload(lines: list[str]) -> list[str]:
    """Under `/* TYPECASTS */` two fields of one object pushed in turn: Delphi follows the pointers again for the second."""
    out: list[str] = []
    for x in lines:
        now, last = _m.parse(x), _m.parse(out[-1]) if out else None
        if _m.TYPECASTS and now and last and now[0] == last[0] == "push" and (a := _m.split_disp(now[1][0])) and (b := _m.split_disp(last[1][0])) \
                and a[0] == b[0] and "es:[di" in a[0] and a[1] != b[1] - 2:
            chain = len(out) - 1
            while chain and (pc := _m.parse(out[chain - 1])) and pc[0] == "les":
                chain -= 1
            out += out[chain:-1]
        out.append(x)
    return out


def sink_les(lines: list[str]) -> list[str]:
    """Move `les r, [bp+n]` down past straight-line register arithmetic that does not touch ES or r.

    Delphi computes the value first and loads the pointer right before the instruction that uses it.
    """
    out = list(lines)
    i = 0
    while i < len(out):
        q = _m.parse(out[i])
        if q and q[0] == "les" and re.fullmatch(r"dword ptr \[bp\+\d+\]", q[1][1]):
            k = i + 1
            while k < len(out):
                r = _m.parse(out[k])
                if r is None or _m.LABEL.match(out[k]) or r[0] in ("call", "ret", "retf", "push", "pop") \
                        or r[0].startswith("j") or {"es", q[1][0]} & _m.regs_in(" ".join(r[1])) or "es:" in " ".join(r[1]):
                    break
                k += 1
            if k > i + 1 and k < len(out) and (pk := _m.parse(out[k])) and "es:" in " ".join(pk[1]):
                out.insert(k - 1, out.pop(i))
                i = k
                continue
        i += 1
    return out


def with_temporary(lines: list[str]) -> list[str]:
    """`mov ax, G; mov dx, G+2; mov L, ax; mov L+2, dx; les r, L` -> `les r, G; mov L, r; mov L+2, es`.

    Delphi's `with P^ do` keeps the pointer in a frame temporary it fills from ES:DI. AX and DX must be dead after.
    """
    out = list(lines)
    for i in range(len(out) - 4):
        q = _m._parse_all(out[i:i + 5])
        if not q or len(q) < 5:
            continue
        x = _m.parse(out[i + 5]) if i + 5 < len(out) else None  # the first field's value may be loaded before the pointer
        value = q[4] if q[4][0] == "mov" and len(q[4][1]) == 2 and q[4][1][0] == "ax" and "es:" not in q[4][1][1] and x and x[0] == "les" else None
        if value and x is not None:
            q[4] = x
        if [x[0] for x in q] != ["mov", "mov", "mov", "mov", "les"]:
            continue
        g, lhs = q[0][1][1], q[2][1][0]
        if q[0][1][0] == "ax" and q[1][1] == ["dx", re.sub(r"(\w+)$", r"\1+2", g)] \
                and q[2][1][1] == "ax" and q[3][1] == [re.sub(r"\[bp-(\d+)\]", lambda m: f"[bp-{int(m.group(1)) - 2}]", lhs), "dx"] \
                and re.fullmatch(r"word ptr \[bp-\d+\]", lhs) and q[4][1][1] == lhs.replace("word ptr", "dword ptr") \
                and _m.dead(out, i + 5, {"dx"} if value else {"ax", "dx"}):
            r = q[4][1][0]
            out[i:i + 5 + bool(value)] = [f"\tles\t{r},{g.replace('word ptr', 'dword ptr')}", f"\tmov\t{lhs},{r}",
                                          f"\tmov\t{q[3][1][0]},es"] + ([out[i + 4]] if value else [])
    # `with G^[i] do`: `mov di, G; mov dx, G+2; add di, ax; mov L, di; mov L+2, dx` -> through `les di, G`
    for i in range(len(out) - 4):
        q = _m._parse_all(out[i:i + 5])
        if not q or [x[0] for x in q] != ["mov", "mov", "add", "mov", "mov"]:
            continue
        g, lhs = q[0][1][1], q[3][1][0]
        r = q[0][1][0]
        if r in ("bx", "di") and g.startswith("word ptr DGROUP:") and q[1][1] == ["dx", g + "+2"] \
                and q[2][1][0] == r and q[3][1][1] == r and re.fullmatch(r"word ptr \[bp-\d+\]", lhs) \
                and q[4][1] == [re.sub(r"\[bp-(\d+)\]", lambda m: f"[bp-{int(m.group(1)) - 2}]", lhs), "dx"] \
                and _m.dead(out, i + 5, {"dx"}):
            out[i:i + 5] = [f"\tles\t{r},{g.replace('word ptr', 'dword ptr')}", out[i + 2], out[i + 3],
                            f"\tmov\t{q[4][1][0]},es"]
            break
    # `with Table[i]^ do`: `mov ax, Table[r]; mov dx, Table[r+2]; mov L, ax; mov L+2, dx` -> through `les di, Table[r]`
    pointers = {q[1][1] for x in out if (q := _m.parse(x)) and q[0] == "les"}
    for i in range(len(out) - 3):
        q = _m._parse_all(out[i:i + 4])
        if not q or [x[0] for x in q] != ["mov"] * 4 or not all(len(x[1]) == 2 for x in q):
            continue
        g, lhs = _m.split_disp(q[0][1][1]), q[2][1][0]
        if g and re.search(r"DGROUP:\w+\[(bx|si|di)", q[0][1][1]) and _m.split_disp(q[1][1][1]) == (g[0], g[1] + 2) \
                and [q[0][1][0], q[1][1][0], q[2][1][1], q[3][1][1]] == ["ax", "dx", "ax", "dx"] and re.fullmatch(r"word ptr \[bp-\d+\]", lhs) \
                and f"d{lhs}" in pointers and _m.dead(out, i + 4, {"ax", "dx"}):
            r = "bx" if "[bx" in q[0][1][1] else "di"
            out[i:i + 4] = [f"\tles\t{r},d{q[0][1][1]}", f"\tmov\t{lhs},{r}", f"\tmov\t{q[3][1][0]},es"]
    # `with G^.Field do`: `mov ax, G+2; mov dx, G; add dx, k; mov L+2, ax; mov L, dx; push L+2; push L`
    for i in range(len(out) - 6):
        q = _m._parse_all(out[i:i + 7])
        if not q or [x[0] for x in q] != ["mov", "mov", "add", "mov", "mov", "push", "push"]:
            continue
        loads = {q[0][1][0]: q[0][1][1], q[1][1][0]: q[1][1][1]}
        stores = {q[3][1][1]: q[3][1][0], q[4][1][1]: q[4][1][0]}
        g, lhs = loads.get("dx", ""), stores.get("dx", "")
        hi = re.sub(r"\[bp-(\d+)\]", lambda m: f"[bp-{int(m.group(1)) - 2}]", lhs)
        if loads.get("ax") == re.sub(r"(\w+)$", r"\1+2", g) and q[2][1][0] == "dx" \
                and re.fullmatch(r"\d+", q[2][1][1]) and stores.get("ax") == hi \
                and re.fullmatch(r"word ptr \[bp-\d+\]", lhs) and q[5][1] == [hi] and q[6][1] == [lhs] \
                and _m.dead(out, i + 7, {"ax", "dx", "es", "bx"}):
            k = int(q[2][1][1])
            # BX, not DI: rename_bx turns it into DI later (and gives up if DI is already used)
            # shortcut: wasm encodes `add di, k` for k < 128 as 83 C7 where Delphi writes 81 C7; force the
            # long form once a field offset below 128 shows up
            out[i:i + 7] = [f"\tles\tbx,{g.replace('word ptr', 'dword ptr')}", f"\tadd\tbx,{k}",
                            f"\tmov\t{lhs},bx", f"\tmov\t{hi},es", "\tpush\tes", "\tpush\tbx"]
    # a local far pointer pushed as words right before it is loaded: Delphi loads first and pushes ES:DI
    for i in range(len(out) - 2):
        a, b, c = (_m.parse(x) for x in out[i:i + 3])
        m = re.fullmatch(r"word ptr \[bp-(\d+)\]", b[1][0]) if b and b[0] == "push" else None
        if m and a == ("push", [f"word ptr [bp-{int(m.group(1)) - 2}]"]) and c and c[0] == "les" \
                and c[1][1] == f"dword ptr [bp-{m.group(1)}]":
            out[i:i + 3] = [out[i + 2], "\tpush\tes", f"\tpush\t{c[1][0]}"]
    return out


def store_order(lines: list[str]) -> list[str]:
    """Load the stored value before the address register (`mov`, or `les` for a far pointer)."""
    out = list(lines)
    # `les r, P; mov ax, M; op ax, es:[r+k]`: Delphi loads the left operand first
    for i in range(len(out) - 2):
        q = _m._parse_all(out[i:i + 3])
        if q and q[0][0] == "les" and q[0][1][0] in ("bx", "di") and q[1][0] == "mov" and q[1][1][0] == "ax" \
                and _m.is_mem(q[1][1][1]) and not ({"es", q[0][1][0]} & _m.regs_in(q[1][1][1])) \
                and q[2][0] in ("add", "sub", "cmp", "and", "or", "xor") and q[2][1][0] == "ax" \
                and q[2][1][1].startswith(f"word ptr es:[{q[0][1][0]}"):
            out[i], out[i + 1] = out[i + 1], out[i]
    # a `les di, G; les di, es:[di+k]` chain, then the value from frame slots, then the store
    for i in range(len(out) - 4):
        q = _m._parse_all(out[i:i + 5])
        r = q[0][1][0] if q and q[0][1] else ""
        if q and r in ("bx", "di") and q[0][0] == q[1][0] == "les" and q[1][1][0] == r \
                and q[1][1][1].startswith(f"dword ptr es:[{r}") and q[2][0] == q[3][0] == "mov" \
                and all(re.fullmatch(r"word ptr \[bp[+-]\d+\]", x[1][1]) and x[1][0] in ("ax", "dx") for x in q[2:4]) \
                and q[4][0] == "mov" and q[4][1][0].startswith(f"word ptr es:[{r}"):
            out[i:i + 4] = out[i + 2:i + 4] + out[i:i + 2]
    # the same with a word: `les di, P; les di, es:[di+k]; mov ax, [bp+n]; mov es:[di], ax`
    for i in range(len(out) - 3):
        q = _m._parse_all(out[i:i + 4])
        if q and [x[0] for x in q] == ["les", "les", "mov", "mov"] and q[1][1][1].startswith(f"dword ptr es:[{q[1][1][0]}") \
                and q[2][1][0] == "ax" and re.match(r"word ptr (?:DGROUP:|\[bp)", q[2][1][1]) \
                and q[3][1][0].startswith(f"word ptr es:[{q[1][1][0]}") and q[3][1][1:] == ["ax"]:
            out[i:i + 3] = [out[i + 2]] + out[i:i + 2]
    # `les r, [bp-n]; mov ax, G; mov dx, G+2; mov es:[r+k], ax; mov es:[r+k+2], dx` (G a global or frame slot): the value first
    for i in range(len(out) - 4):
        q = _m._parse_all(out[i:i + 5])
        r = q[0][1][0] if q and q[0][1] else ""
        if q and q[0][0] == "les" and r in ("bx", "di") and re.fullmatch(r"dword ptr (?:\[bp-\d+\]|DGROUP:.*)", q[0][1][1]) \
                and [x[0] for x in q[1:]] == ["mov"] * 4 and [q[1][1][0], q[2][1][0]] == ["ax", "dx"] \
                and all(re.match(r"word ptr (?:DGROUP:|\[bp[+-])", x[1][1]) for x in q[1:3]) \
                and not (i and "[bp+" in q[1][1][1] and re.match(r"\tmov\tword ptr \[bp-", out[i - 1])) \
                and [q[3][1][1], q[4][1][1]] == ["ax", "dx"] and all(x[1][0].startswith(f"word ptr es:[{r}") for x in q[3:]):
            out[i:i + 3] = out[i + 1:i + 3] + [out[i]]
    for i in range(len(out) - 2):
        a, b, c = _m.parse(out[i]), _m.parse(out[i + 1]), _m.parse(out[i + 2])
        if a and b and c and a[0] in ("mov", "les") and b[0] == c[0] == "mov" and len(c[1]) == 2 \
                and not (a[0] == "les" and "es" in _m.regs_in(" ".join(b[1]))) and a[1][0] in _m.BYTE_PARTS \
                and a[1][0] in _m.regs_in(c[1][0]) and _m.is_mem(c[1][0]) and not _m.is_mem(b[1][0]) \
                and _m.regs_in(b[1][0]) and _m.regs_in(b[1][0]) == _m.regs_in(c[1][1]) \
                and not (_m.regs_in(b[1][0]) & _m.regs_in(a[1][0])) \
                and not (_m.regs_in(b[1][1]) & _m.regs_in(a[1][0])) and not (_m.regs_in(a[1][1]) & _m.regs_in(b[1][0])):
            out[i], out[i + 1] = out[i + 1], out[i]
    return out


def _boolean_join(lines: list[str], k: int) -> bool:
    """Label k is `jcc L; <one instruction>; L:` with no other jump to L (a Boolean's `inc ax`)."""
    ml = _m.LABEL.match(lines[k])
    if ml is None:
        return False
    name = ml.group(1)
    code = [x for x in range(k - 1, -1, -1) if _m.parse(lines[x])][:2]
    jumps = [x for x in lines if (q := _m.parse(x)) and q[0].startswith("j") and q[1] and q[1][0].split()[-1] == name]
    return len(code) == 2 and len(jumps) == 1 and (q := _m.parse(lines[code[1]])) is not None \
        and q[0].startswith("j") and q[0] != "jmp" and q[1][0].split()[-1] == name \
        and _m._must_parse(lines[code[0]])[0] not in ("jmp", "ret", "retf", "call")


def _es_di_holds(lines: list[str], at: int, slot: int) -> bool:
    """ES:DI still holds the far pointer in frame slot `[bp+slot]` (slot may be negative) at `at`,
    in straight-line code back to its `les`."""
    for k in range(at - 1, -1, -1):
        line = lines[k]
        q = _m.parse(line)
        if _m.LABEL.match(line) and _boolean_join(lines, k):
            continue
        if _m.LABEL.match(line) or (q and q[0] in ({"call", "ret", "retf"} | _m.IMPLICIT) - {"cwd", "cbw", "mul", "imul", "div", "idiv"}):
            return False
        if q is None:
            continue
        if q[0] == "db":
            return False  # raw bytes (an encoded `add di, k`): their effect on ES:DI is not parsed
        if q == ("les", ["di", f"dword ptr [bp{slot:+d}]"]):
            return True
        if q == ("mov", [f"word ptr [bp{slot:+d}]", "di"]) and k + 1 < at \
                and _m.parse(lines[k + 1]) == ("mov", [f"word ptr [bp{slot + 2:+d}]", "es"]):
            return True  # the slot was filled from ES:DI
        if q == ("mov", [f"word ptr [bp{slot + 2:+d}]", "es"]) and k > 0 \
                and _m.parse(lines[k - 1]) == ("mov", [f"word ptr [bp{slot:+d}]", "di"]):
            continue  # high half of the ES:DI spill pair
        if q[0] == "mov" and _m.is_mem(q[1][0]) and (f"[bp{slot:+d}]" in q[1][0] or f"[bp{slot + 2:+d}]" in q[1][0]):
            return False
        if q[0] in ("les", "pop") or (q[1] and not _m.is_mem(q[1][0]) and {"es", "di"} & _m.regs_in(q[1][0])):
            return False
    return False


def _next_callee(lines: list[str], start: int) -> str:
    for line in lines[start:]:
        m = re.match(r"\s*call\s+(?:(?:far|near) ptr\s+)?(\w+)", line)
        if m:
            return m.group(1).upper()[:_m.IDENT]
    return ""


def _pushed_kinds(lines: list[str], start: int) -> list[str]:
    """What the two words pushed right before start are to the callee that pops them, calls in later arguments skipped."""
    depth = 0  # words pushed since
    for line in lines[start:]:
        q = _m.parse(line)
        if not q:
            continue
        if q[0] == "push":
            depth += q[1] != ["cs"]
        elif q[0] == "call":
            callee = q[1][0].split()[-1].upper()[:_m.IDENT]
            kinds = [] if re.fullmatch(r"[NF]_LX\w+@", callee) else _m.CALLEE_PUSHES.get(callee)  # Borland's LongInt multiply takes registers
            if kinds is None:
                return []
            if len(kinds) > depth:
                return kinds[len(kinds) - depth - 2:len(kinds) - depth] if len(kinds) >= depth + 2 else []
            depth -= len(kinds)
    return []


def _assigned_value(lines: list[str], start: int) -> bool:
    """The object pushed right before start is TPersistent.Assign's Source, a value: only Self follows it, and the call
    goes through VMT slot 8."""
    pushes = 0
    for q in (_m.parse(x) for x in lines[start:]):
        if q and q[0] == "call":
            return pushes == 2 and re.fullmatch(r"dword ptr es:\[\w+\+8\]", q[1][0]) is not None
        pushes += bool(q) and q[0] == "push"
    return False


def _named_value(lines: list[str], start: int) -> bool:
    """The far pointer pushed right before start goes to a parameter `/* REF ARGS n */` leaves out, or to
    a TObject one of a routine so tagged: a value."""
    if _assigned_value(lines, start):
        return True
    callee = _next_callee(lines, start)
    kinds, refs = _m.CALLEE_PUSHES.get(callee, []), _m.REF_CALLEES.get(callee, {0})
    later = 0
    for line in lines[start:]:
        q = _m.parse(line)
        if q and q[0] == "call":
            break
        later += bool(q) and q[0] == "push" and q[1] != ["cs"]  # a far return address is no argument
    at = len(kinds) - later - 2
    return at >= 0 and 0 not in refs and (kinds[at] == "L" or kinds[at] == "P" and kinds[:at + 1].count("P") not in refs)


def _es_di_free(lines: list[str], start: int) -> bool:
    """No instruction from start up to the next call reads or writes ES or DI (a reload of either
    before any read of it frees that register)."""
    free: set[str] = set()
    for line in lines[start:]:
        q = _m.parse(line)
        if _m.LABEL.match(line) or (q and (q[0] in ("ret", "retf", "jmp", "db") or q[0].startswith(("j", "loop"))
                                        or q[0] in _m.IMPLICIT - {"cwd", "cbw", "mul", "imul", "div", "idiv"})):
            return False
        if q and q[0] == "call":
            if ({"es", "di"} - free) & _m.regs_in(" ".join(q[1])):
                return False
            callee = q[1][0].split()[-1].upper()[:_m.IDENT] if q[1] else ""
            if "di" not in free and "di" in _m._REG_CALL_READS.get(callee, set()):
                return False
            return True
        if q and q[0] == "les" and not ({"es", "di"} - free) & _m.regs_in(q[1][1]):
            free |= {"es"} | ({"di"} if q[1][0] == "di" else set())  # reloaded before any read
            if free == {"es", "di"}:
                return True
            continue
        if q and q[0] in ("lea", "mov") and q[1][0] == "di" and not ({"es", "di"} - free) & _m.regs_in(q[1][1]):
            free |= {"di"}
            continue
        if q and (({"es", "di"} - free) & _m.regs_in(" ".join(q[1]))):
            return False
    return False


def pointer_slots(source: str) -> dict[str, set[int]]:
    """Map `{FUNC: {bp+N}}` of far-pointer parameter slots from C prototypes (Pascal left-to-right; far=bp+6, near=bp+4; ptr/long=4B, else 2B; `REFERENCE(Name)` TObjects included)."""
    out: dict[str, set[int]] = {}
    for m in re.finditer(r"^(?:(?:unsigned|signed|struct)\s+)?\w+\s+(?:far\s*\*\s*)?(far|near)\s+pascal\s+(\w+)\s*\(([^)]*)\)", source, re.M):
        dist, name, params = m.groups()
        cast = set(re.findall(r"\bREFERENCE\((\w+)\)", source[m.end():source.find("\n}", m.end())])) \
            if source[m.end():].lstrip().startswith("{") else set()
        offset = 6 if dist == "far" else 4
        slots: set[int] = set()
        for param in reversed([x.strip() for x in params.split(",") if x.strip() not in ("", "void")]):
            if "far *" in param or "far*" in param or param.split()[-1] in cast:
                slots.add(offset)
                offset += 4
            elif re.match(r"long\s+double\b", param):
                offset += 10
            elif re.match(r"double\b", param):
                offset += 8
            elif re.match(r"(?:unsigned\s+)?long\b|float\b|TObject\b|TPoint\b", param):
                offset += 4
            else:
                offset += 2
        out[name.upper()[:_m.IDENT]] = slots
    return out


def compiled_frames(lines: list[str]) -> dict[str, int]:
    """{FUNCTION: the bytes of locals Borland gives it}, for those that have any."""
    out: dict[str, int] = {}
    name = ""
    for x in lines:
        if m := re.match(r"(\w+)\tproc\b", x):
            name = m[1]
        elif m := re.match(r"\tenter\t(\d+),", x):
            out[name] = int(m[1])
    return out


def split_names(field: str) -> list[str]:
    """`Word A, B` as its two fields."""
    kind, _, names = field.partition(" ")
    return [f"{kind} {name.strip()}" for name in names.split(",")] if "*" not in field and "(" not in field else [field]


def local_pointer_slots(source: str, frames: dict[str, int]) -> dict[str, set[int]]:
    """{FUNCTION: frame offsets [bp-N] of far pointer fields in its `struct { ... } L;` frame layout}.

    Only definitions whose body opens with that struct: it fills the frame of n bytes from [bp-n] upward, first field
    lowest. A routine that copies a string parameter first keeps Borland's pushes.
    """
    out: dict[str, set[int]] = {}
    for name, fields in re.findall(
            r"^\w+\s+(?:far\s*\*\s*)?(?:far\s+|near\s+)?pascal\s+(\w+)\s*\([^)]*\)\s*\n\{\s*struct\s*\{([^}]*)\}\s*L;(?!(?:\s|/\*.*?\*/)*StrParam\()",
            source, re.M):
        if name.upper()[:_m.IDENT] not in frames:
            continue
        offset, slots = -frames[name.upper()[:_m.IDENT]], set()
        for field in (y for x in fields.split(";") if x.strip() for y in split_names(x.strip())):
            m = re.fullmatch(r"(\w+)\s+(far\s*\*\s*)?(\w+)(?:\[(\d+)\])?", field)
            if m is None or not m.group(2) and m.group(1) not in _m.FIELD_SIZES:
                break  # an unparsed field: later offsets would be guesses
            if m.group(2):
                if m.group(3).startswith("With") or f"CREATE_BITMAP(L.{m.group(3)})" in source:
                    slots.add(offset)
                offset += 4
            else:
                offset += _m.FIELD_SIZES[m.group(1)] * int(m.group(4) or 1)
        out[name.upper()[:_m.IDENT]] = slots
    return out


def frame_pointer_args(lines: list[str]) -> list[str]:
    """Rewrite far-ptr local pushes to `push es; push di` (if live) or `les di, [bp-n]; push es; push di` (ES/DI dead), and field loads into `[bp-n]` to `les di, es:[di+k]`."""
    out = list(lines)
    i = 0
    while i < len(out):
        w = [_m.parse(x) for x in out[i:i + 4]] + [None] * 4
        if all(w[:4]) and w[0][0] == w[1][0] == w[2][0] == w[3][0] == "mov" and w[0][1][0] == "ax" \
                and w[1][1][0] == "dx" and (m := re.fullmatch(r"word ptr es:\[di(?:\+(\d+))?\]", w[0][1][1])) \
                and w[1][1][1] == f"word ptr es:[di+{int(m.group(1) or 0) + 2}]" \
                and (s := re.fullmatch(r"word ptr \[bp-(\d+)\]", w[2][1][0])) and -int(s.group(1)) in _m.POINTERS \
                and w[2][1][1] == "ax" and w[3][1] == [f"word ptr [bp{-int(s.group(1)) + 2:+d}]", "dx"] \
                and _m.dead(out, i + 4, {"ax", "dx"}):
            source = f"es:[di+{m.group(1)}]" if m.group(1) else "es:[di]"
            out[i:i + 4] = [f"\tles\tdi,dword ptr {source}", f"\tmov\t{w[2][1][0]},di", f"\tmov\t{w[3][1][0]},es"]
            if i + 3 < len(out) and _m.parse(out[i + 3]) == ("les", ["di", f"dword ptr [bp-{s.group(1)}]"]):
                del out[i + 3]  # ES:DI already hold it
            else:
                # the `les` now overwrites ES:DI; a later use that counted on the old pointer gets its load back
                nxt = next((px for x in out[i + 3:] if (px := _m.parse(x)) and ({"es", "di"} & _m.regs_in(" ".join(px[1]))
                                                                            or px[0] in ("call", "ret", "retf"))), None)
                held = next((px[1][1] for x in reversed(out[:i]) if (px := _m.parse(x)) and px[0] == "les"
                             and px[1][0] == "di"), None)
                if nxt and nxt[0] not in ("call", "ret", "retf") and held and "es:" not in held \
                        and not (nxt[0] in ("les", "mov") and nxt[1][0] == "di" and "di" not in _m.regs_in(nxt[1][1])):
                    out.insert(i + 3, f"\tles\tdi,{held}")
            i += 3
            continue
        if all(w[:4]) and [x[0] for x in w[:4]] == ["mov", "add", "push", "push"] and w[0][1][0] == w[1][1][0] == "ax" \
                and (s := re.fullmatch(r"word ptr \[bp-(\d+)\]", w[0][1][1])) \
                and re.fullmatch(r"\d+", w[1][1][1]) and w[3][1] == ["ax"] \
                and w[2][1] == [f"word ptr [bp{-int(s.group(1)) + 2:+d}]"] and _m.dead(out, i + 4, {"ax"}):
            slot, k = -int(s.group(1)), int(w[1][1][1])
            add = [f"\tdb\t81h,0C7h,{k & 0xFF},{k >> 8}", "\tpush\tes", "\tpush\tdi"]  # Delphi's imm16 `add di, k`
            if _es_di_holds(out, i, slot):
                out[i:i + 4] = add
                nxt = next((px for x in out[i + 3:] if (px := _m.parse(x)) and ({"es", "di"} & _m.regs_in(" ".join(px[1]))
                                                                            or px[0] in ("call", "ret", "retf"))), None)
                if nxt and nxt[0] not in ("call", "ret", "retf") \
                        and not (nxt[0] in ("les", "mov") and nxt[1][0] == "di" and "di" not in _m.regs_in(nxt[1][1])):
                    out.insert(i + 3, f"\tles\tdi,dword ptr [bp{slot:+d}]")  # a later use counted on ES:DI holding the slot
                i += 3
                continue
            if _es_di_free(out, i + 4):
                out[i:i + 4] = [f"\tles\tdi,dword ptr [bp{slot:+d}]"] + add
                i += 4
                continue
        if w[0] and w[1] and w[0][0] == w[1][0] == "push" \
                and (s := re.fullmatch(r"word ptr \[bp-(\d+)\]", w[1][1][0])) and -int(s.group(1)) in _m.POINTERS \
                and w[0][1][0] == f"word ptr [bp{-int(s.group(1)) + 2:+d}]":
            slot = -int(s.group(1))
            if _assigned_value(out, i + 2):
                i += 2
                continue
            if _es_di_holds(out, i, slot):
                out[i:i + 2] = ["\tpush\tes", "\tpush\tdi"]
                i += 2
                continue
            if _m.dead(out, i + 2, {"es", "di"}):
                out[i:i + 2] = [f"\tles\tdi,dword ptr [bp{slot:+d}]", "\tpush\tes", "\tpush\tdi"]
                i += 3
                continue
        i += 1
    return out


def virtual_self(lines: list[str]) -> list[str]:
    """A virtual call on an object held in a field: Borland pushes Self word by word, then reloads it
    to reach the VMT (`push es:[di+k+2]; push es:[di+k]; les di, es:[di+k]; les di, es:[di]`); Delphi
    loads it once: `les di, es:[di+k]; push es; push di; les di, es:[di]`."""
    out = list(lines)
    for i in range(len(out) - 3):
        w = _m._parse_all(out[i:i + 4])
        if w and w[0][0] == w[1][0] == "push" and (m := re.fullmatch(r"word ptr es:\[di\+(\d+)\]", w[1][1][0])) \
                and w[0][1][0] == f"word ptr es:[di+{int(m.group(1)) + 2}]" \
                and w[2] == ("les", ["di", f"dword ptr es:[di+{m.group(1)}]"]) \
                and w[3] == ("les", ["di", "dword ptr es:[di]"]):
            out[i:i + 3] = [out[i + 2], "\tpush\tes", "\tpush\tdi"]
    return out


def embedded_self_call(lines: list[str]) -> list[str]:
    """For virtual calls on an object embedded at `+K` inside far global `G`, form Self in ES:DI (`les di, G; add di, K; push es; push di; mov di, es:[di+9]`)."""
    out = list(lines)
    for i in range(len(out) - 4):
        w = _m._parse_all(out[i:i + 5])
        if w and w[0][0] == "mov" and w[0][1][0] == "ax" and w[0][1][1].startswith("word ptr DGROUP:") \
                and w[1][0] == "add" and w[1][1][0] == "ax" and re.fullmatch(r"\d+", w[1][1][1]) \
                and w[2] == ("push", [w[0][1][1] + "+2"]) and w[3] == ("push", ["ax"]) \
                and w[4] == ("mov", ["di", f"word ptr es:[di+{int(w[1][1][1]) + 9}]"]) and _m.dead(out, i + 5, {"ax"}):
            out[i:i + 5] = [f"\tles\tdi,dword ptr {w[0][1][1][len('word ptr '):]}", f"\tadd\tdi,{w[1][1][1]}",
                            "\tpush\tes", "\tpush\tdi", "\tmov\tdi,word ptr es:[di+9]"]
    return out


def callee_pushes(source: str) -> dict[str, list[str]]:
    """{NAME: push kinds in push order} from every pascal prototype or definition in the C source.

    Pascal pushes arguments left to right, a 4-byte one high word first:
    a far pointer gives "P", "p", a long or a TObject "L", "l", anything else "w".
    """
    out: dict[str, list[str]] = {}
    for name, params in re.findall(r"\bpascal\s+(\w+)\s*\(([^)]*)\)", source):
        kinds: list[str] = []
        for param in (x.strip() for x in params.split(",")):
            if param in ("", "void"):
                continue
            if re.search(r"\bfar\s*\*", param):
                kinds += ["P", "p"]
            elif re.match(r"(?:(?:unsigned\s+)?long|TObject)\b", param):
                kinds += ["L", "l"]
            else:
                kinds.append("w")
        out[name.upper()[:_m.IDENT]] = kinds
    return out


def embedded_param_call(lines: list[str]) -> list[str]:
    """The same call on an object embedded at offset K in the one a pointer parameter or global P names: Borland reloads P
    for the VMT (`les di, P; add di, K; push es; push di; les di, P; mov di, es:[di+K+9]`), Delphi keeps ES:DI."""
    out = list(lines)
    i = 0
    while i < len(out) - 5:
        w = _m._parse_all(out[i:i + 6])
        w5 = _m._parse_all(out[i:i + 5])
        if w and w[0][0] == "les" and w[0][1][0] == "di" and w[1][0] == "add" and w[1][1][0] == "di" \
                and re.fullmatch(r"\d+", w[1][1][1]) and w[2] == ("push", ["es"]) and w[3] == ("push", ["di"]) \
                and w[4] == w[0] and w[5] == ("mov", ["di", f"word ptr es:[di+{int(w[1][1][1]) + 9}]"]):
            out[i + 4:i + 6] = ["\tmov\tdi,word ptr es:[di+9]"]
        elif w5 and w5[0][0] == "mov" and w5[0][1][0] == "ax" and (p := re.fullmatch(r"word ptr \[bp\+(\d+)\]", w5[0][1][1])) \
                and w5[1][0] == "add" and w5[1][1][0] == "ax" and re.fullmatch(r"\d+", w5[1][1][1]) \
                and w5[2] == ("push", [f"word ptr [bp+{int(p[1]) + 2}]"]) and w5[3] == ("push", ["ax"]) \
                and w5[4] == ("mov", ["di", f"word ptr es:[di+{int(w5[1][1][1]) + 9}]"]) and _m.dead(out, i + 5, {"ax"}):
            out[i:i + 5] = [f"\tadd\tdi,{w5[1][1][1]}", "\tpush\tes", "\tpush\tdi", "\tmov\tdi,word ptr es:[di+9]"]  # DI holds P
        i += 1
    return out


def local_reference(lines: list[str]) -> list[str]:
    """A frame string passed by reference before a field of a parameter's object (`push ss; lea ax, T; push ax;
    mov ax, P; add ax, K; push P+2; push ax`): Delphi forms T's offset in the index register, so P is loaded again."""
    out = list(lines)
    for i in range(len(out) - 6):
        q = _m._parse_all(out[i:i + 7])
        if q and [x[0] for x in q[3:]] == ["mov", "add", "push", "push"] and q[4][1][0] == "ax" and q[6][1] == ["ax"] \
                and q[3][1][0] == "ax" and q[3][1][1].startswith("word ptr [bp+") and q[0] == ("push", ["ss"]) and q[1][0] == "lea" and q[1][1][0] == "ax" and q[2] == ("push", ["ax"]) \
                and not (i and _m.parse(out[i - 1]) == ("push", ["ss"])) \
                and _m.dead(out, i + 3, {"ax"}) and _m.dead(out, i, {"bx"}):
            out[i:i + 3] = [f"\tlea\tbx,{q[1][1][1]}", "\tpush\tss", "\tpush\tbx"]
    return out


def spilled_element(lines: list[str]) -> list[str]:
    """`P^.Table^[P^.Index]` passed by reference: Borland loads the table's address first and saves P around the index;
    Delphi scales the index in AX, then follows the pointers in ES:BX."""
    out = list(lines)
    i = 0
    while i < len(out) - 11:
        w = _m._parse_all(out[i:i + 12])
        if w and [x[0] for x in w] == ["mov", "push", "push", "les", "mov", "shl", "add", "add", "pop", "pop", "push", "push"] \
                and w[0][1][0] == "ax" and (table := re.fullmatch(r"word ptr es:\[bx\+(\d+)\]", w[0][1][1])) \
                and w[1][1] == ["bx"] and w[2][1] == ["es"] and w[4][1][0] == w[5][1][0] == "dx" and w[6][1] == ["ax", "dx"] \
                and w[7][1][0] == "ax" and w[10][1] == [f"word ptr es:[bx+{int(table[1]) + 2}]"] and w[11][1] == ["ax"] \
                and _m.parse(out[i - 1]) == w[3] and _m.dead(out, i + 12, {"ax", "bx", "dx"}):
            out[i - 1:i + 12] = [out[i + 3], f"\tmov\tax,{w[4][1][1]}", f"\tshl\tax,{w[5][1][1]}",
                                 f"\tles\tbx,dword ptr es:[bx+{table[1]}]", "\tadd\tbx,ax", f"\tadd\tbx,{int(w[7][1][1]) & 0xFFFF}",
                                 "\tpush\tes", "\tpush\tbx"]
        i += 1
    return out


def far_field_args(lines: list[str]) -> list[str]:
    """`push es:[di+N+2]; push es:[di+N]` for a far pointer argument -> `les di, es:[di+N]; push es; push di`.

    The callee's prototype says which pushes are far pointers; LongInt fields push the same way.
    """
    out = list(lines)
    for c, line in enumerate(out):
        q = _m.parse(line)
        if not (q and q[0] == "call"):
            continue
        callee = q[1][0].split()[-1]
        kinds = _m.CALLEE_PUSHES.get(callee, [])
        pushes = []
        for k in range(c - 1, -1, -1):
            r = _m.parse(out[k])
            if _m.LABEL.match(out[k]) or (r and (r[0] == "call" or r[0].startswith("j"))):
                break
            if r and r[0] == "push":
                pushes.insert(0, k)
        if pushes and pushes[-1] == c - 1 and _m._must_parse(out[c - 1])[1] == ["cs"]:
            pushes.pop()  # a far return address is no argument
        pushes = pushes[-len(kinds):] if kinds else []
        for n, kind in enumerate(kinds[-len(pushes):] if pushes else []):
            if kind != "P" or n + 1 >= len(pushes) or pushes[n + 1] != pushes[n] + 1:
                continue
            # which of the callee's pointer parameters this is, from 1
            by_ref = _m.REF_CALLEES.get(callee, set()) & {0, kinds[:len(kinds) - len(pushes) + n + 1].count("P")}
            if callee in _m.REF_CALLEES and not by_ref:
                continue  # `/* REF ARGS n */` says this one is a value
            hi, lo = _m._must_parse(out[pushes[n]]), _m._must_parse(out[pushes[n] + 1])
            seg = "ss" if "ss:" in lo[1][0] else "es"  # SS: a field of the enclosing routine's frame
            mh = re.fullmatch(rf"word ptr {seg}:\[di(?:\+(\d+))?\]", hi[1][0])
            ml = re.fullmatch(rf"word ptr {seg}:\[di(?:\+(\d+))?\]", lo[1][0])
            disp = int(ml.group(1) or 0) if ml else 0
            fh = re.fullmatch(r"word ptr \[bp-(\d+)\]", hi[1][0])
            fl = re.fullmatch(r"word ptr \[bp-(\d+)\]", lo[1][0])
            if by_ref and fh and fl and int(fh.group(1)) == int(fl.group(1)) - 2 and _m.dead(out, pushes[n] + 2, {"es", "di"}):
                at = pushes[n]  # the address of a far pointer local's target (a `var` or string argument)
                out[at:at + 2] = [f"\tles\tdi,dword ptr [bp-{fl.group(1)}]", "\tpush\tes", "\tpush\tdi"]
                return far_field_args(out)
            gh = re.fullmatch(r"word ptr DGROUP:([\w@]+?)(?:\+(\d+))?", hi[1][0])
            gl = re.fullmatch(r"word ptr DGROUP:([\w@]+?)(?:\+(\d+))?", lo[1][0])
            if by_ref and gh and gl and gh.group(1) == gl.group(1) \
                    and int(gh.group(2) or 0) == int(gl.group(2) or 0) + 2 and _m.dead(out, pushes[n] + 2, {"es", "di"}):
                at = pushes[n]
                out[at:at + 2] = [f"\tles\tdi,dword ptr {lo[1][0].removeprefix('word ptr ')}", "\tpush\tes", "\tpush\tdi"]
                return far_field_args(out)
            at = pushes[n]
            field = f"{seg}:[di+{disp}]" if disp else f"{seg}:[di]"
            holder = _m.parse(out[at - 1])
            if mh and ml and int(mh.group(1) or 0) == disp + 2 and [_m.parse(x) for x in out[at + 2:at + 4]] == [("push", ["es"]), ("push", ["di"])] \
                    and holder and holder[0] == "les" and "di" not in _m.regs_in(holder[1][1]):  # its object is the next argument
                out[at:at + 2] = [f"\tles\tdi,dword ptr {field}", "\tpush\tes", "\tpush\tdi", out[at - 1]]
                return far_field_args(out)
            if mh and ml and int(mh.group(1) or 0) == disp + 2 and _m.dead(out, pushes[n] + 2, {"es", "di"}):
                out[at:at + 2] = [f"\tles\tdi,dword ptr {field}", "\tpush\tes", "\tpush\tdi"]
                return far_field_args(out)
    return out


def far_args(lines: list[str]) -> list[str]:
    """Lower far-pointer arg pushes to Delphi forms (requires ES/DI dead to call; frame forms require `pointer_slots`):
    `push [bp+N+2]; push [bp+N]` -> `les di, [bp+N]; push es; push di` (plus imm16 `add di, K` if AX dead);
    `push ds; push offset X` -> `mov di, offset X; push ds; push di`;
    `push 0; push 0` (nil) -> `xor ax, ax; push ax; push ax`;
    far global `push [G+2]; push [G]` -> `les di, [G]; push es; push di`.
    """
    out = list(lines)
    pointers = _m.POINTERS | {  # and the `with` temporaries, stored from ES:DI
        int(m[1]) for x, y in zip(out, out[1:]) if (m := re.fullmatch(r"\tmov\tword ptr \[bp(-\d+)\],di", x))
        and y == f"\tmov\tword ptr [bp{int(m[1]) + 2:+d}],es"}
    i = 0
    while i < len(out):
        w = [_m.parse(x) for x in out[i:i + 4]] + [None] * 4
        def frame(op: str) -> int | None:
            m = re.fullmatch(r"word ptr \[bp([+-]\d+)\]", op)
            return int(m.group(1)) if m else None
        if w[0] and w[1] and w[0][0] == w[1][0] == "push" and (f1 := frame(w[1][1][0])) is not None and f1 in pointers \
                and frame(w[0][1][0]) == f1 + 2 and _named_value(out, i + 2) \
                and (f1 not in _m.VAR_SLOTS or f1 != 6 and _m.REF_CALLEES.get(_next_callee(out, i + 2)) == set()):
            i += 2
            continue
        if w[0] and w[1] and w[0][0] == w[1][0] == "push" and (f1 := frame(w[1][1][0])) is not None and f1 in pointers \
                and frame(w[0][1][0]) == f1 + 2 and _es_di_holds(out, i, f1):
            out[i:i + 2] = ["\tpush\tes", "\tpush\tdi"]
            i += 2
            continue
        if w[0] and w[1] and w[0][0] == w[1][0] == "push" and (f1 := frame(w[1][1][0])) is not None and f1 in pointers \
                and frame(w[0][1][0]) == f1 + 2 and w[2] and w[3] and w[2][0] == w[3][0] == "push":
            held = next((n for n in sorted(pointers) if _es_di_holds(out, i, n)
                         and (w[2][1], w[3][1]) in ((["es"], ["di"]), ([f"word ptr [bp{n + 2:+d}]"], [f"word ptr [bp{n:+d}]"]))), None)
            if held is not None:  # Delphi loads this pointer, then reloads the one ES:DI held
                out[i:i + 4] = [f"\tles\tdi,dword ptr [bp{f1:+d}]", "\tpush\tes", "\tpush\tdi",
                                f"\tles\tdi,dword ptr [bp{held:+d}]", "\tpush\tes", "\tpush\tdi"]
                i += 6
                continue
        if w[0] and w[1] and w[0][0] == w[1][0] == "push" and (f1 := frame(w[1][1][0])) is not None and f1 in pointers \
                and frame(w[0][1][0]) == f1 + 2 and _m.dead(out, i + 2, {"es", "di"}):
            out[i:i + 2] = [f"\tles\tdi,dword ptr [bp{f1:+d}]", "\tpush\tes", "\tpush\tdi"]
            i += 3
            continue
        def slot(op: str) -> int | None:
            m = re.fullmatch(r"word ptr \[bp([+-]\d+)\]", op)
            return int(m.group(1)) if m else None
        if w[0] and w[1] and w[2] and w[3] and [w[0][0], w[1][0], w[2][0], w[3][0]] == ["mov", "add", "push", "push"] and w[0][1][0] == "ax" \
                and w[1][1][0] == "ax" and re.fullmatch(r"\d+", w[1][1][1]) and w[3][1] == ["ax"] \
                and (s0 := slot(w[0][1][1])) is not None and slot(w[2][1][0]) == s0 + 2 \
                and _es_di_holds(out, i, s0) and _m.dead(out, i + 4, {"ax"}):
            # ES:DI already holds the pointer: advance DI, then rebase the later `es:[di+n]` reads on it
            k = int(w[1][1][1])
            new = out[:i] + [f"\tdb\t81h,0C7h,{k & 0xFF},{k >> 8}", "\tpush\tes", "\tpush\tdi"] + out[i + 4:]
            if len(new) > i + 4 and (_m.parse(new[i + 3]), (_m.parse(new[i + 4]) or ("",))[0]) == (w[0], "add"):
                # then another field's address in the same record: Delphi reloads the pointer the advance lost
                new.insert(i + 3, f"\tles\tdi,d{w[0][1][1]}")
            elif len(new) > i + 4 and re.search(r"byte ptr es:\[di\+\d+\]", new[i + 3]) and (_m.parse(new[i + 4]) or ("",))[0] in ("mov", "xor"):
                new.insert(i + 3, f"\tles\tdi,d{w[0][1][1]}")  # or a Byte field passed next, widened
            for m in range(i + 3, len(new)):
                q = _m.parse(new[m])
                if _m.LABEL.match(new[m]) or q is None or q[0] in ("call", "ret", "retf"):
                    break
                if re.search(r"es:\[di\]", new[m]):
                    new = None  # a read below the offset has no `es:[di+n]` form
                    break
                n = re.search(r"es:\[di\+(\d+)\]", new[m])
                if n:
                    d = int(n.group(1)) - k
                    if d < 0:
                        new = None
                        break
                    new[m] = new[m].replace(n.group(0), f"es:[di+{d}]" if d else "es:[di]")
                if q[1] and not _m.is_mem(q[1][0]) and {"es", "di"} & _m.regs_in(q[1][0]) or q[0] in ("les", "pop"):
                    break
            if new is not None:
                out = new
                i += 3
                continue
        if w[0] and w[1] and w[2] and w[3] and [w[0][0], w[1][0], w[2][0], w[3][0]] == ["mov", "add", "push", "push"] and w[0][1][0] == "ax" \
                and w[1][1][0] == "ax" and re.fullmatch(r"\d+", w[1][1][1]) and w[3][1] == ["ax"] \
                and (f0 := frame(w[0][1][1])) is not None and f0 in pointers and frame(w[2][1][0]) == f0 + 2 \
                and _es_di_free(out, i + 4) and _m.dead(out, i + 4, {"ax"}):
            k = int(w[1][1][1])
            out[i:i + 4] = [f"\tles\tdi,dword ptr [bp{f0:+d}]",
                            f"\tdb\t81h,0C7h,{k & 0xFF},{k >> 8}", "\tpush\tes", "\tpush\tdi"]
            i += 4
            continue
        g = re.fullmatch(r"word ptr DGROUP:(\w+)", w[0][1][1]) if w[0] and w[1] and w[2] and w[3] and len(w[0][1]) == 2 else None
        if g and w[0] and w[1] and w[2] and w[3] and [w[0][0], w[1][0], w[2][0], w[3][0]] == ["mov", "add", "push", "push"] \
                and w[0][1][0] == w[1][1][0] == "ax" and re.fullmatch(r"\d+", w[1][1][1]) and w[3][1] == ["ax"] \
                and w[2][1] == [f"word ptr DGROUP:{g.group(1)}+2"] and _es_di_free(out, i + 4) and _m.dead(out, i + 4, {"ax"}):
            k = int(w[1][1][1])  # `les di, G; add di, k` (Delphi's 81 C7 imm16 form)
            out[i:i + 4] = [f"\tles\tdi,dword ptr DGROUP:{g.group(1)}",
                            f"\tdb\t81h,0C7h,{k & 0xFF},{k >> 8}", "\tpush\tes", "\tpush\tdi"]
            i += 4
            continue
        if w[0] == ("push", ["0"]) and w[1] == ("push", ["ax"]) and i > 0 \
                and ((prev := _m.parse(out[i - 1])) in (("mov", ["ah", "0"]), ("xor", ["ah", "ah"]))
                     or prev and prev[0] in ("add", "sub") and prev[1][0] == "ax") \
                and _m.dead(out, i + 2, {"dx"}):
            if _pushed_kinds(out, i + 2) == ["L", "l"]:
                # a zero-extended Byte or a Word sum widened to a LongInt argument: Delphi zero-extends in DX:AX
                out[i:i + 2] = ["\txor\tdx,dx", "\tpush\tdx", "\tpush\tax"]
                i += 3
                continue
        if w[0] == ("push", ["0"]) and w[1] and w[1][0] == "push" and _m.is_mem(w[1][1][0]) \
                and w[1][1][0].startswith("word ptr") and _m.dead(out, i + 2, {"ax", "dx"}):
            if _pushed_kinds(out, i + 2) == ["L", "l"]:
                # a Word widened to a LongInt argument: Delphi zero-extends in DX:AX
                out[i:i + 2] = [f"\tmov\tax,{w[1][1][0]}", "\txor\tdx,dx", "\tpush\tdx", "\tpush\tax"]
                i += 4
                continue
        src = w[0][1][1] if w[0] and w[0][0] == "mov" and len(w[0][1]) == 2 and w[0][1][0] == "dx" else ""
        g = re.fullmatch(r"word ptr DGROUP:(\w+)", src)
        f = re.fullmatch(r"word ptr es:\[di(?:\+(\d+))?\]", src)
        f_src = frame(src)
        hi = (f"word ptr [bp{f_src + 2:+d}]" if f_src is not None and f_src in pointers else f"word ptr DGROUP:{g.group(1)}+2" if g and g.group(1) in _m.FAR_GLOBALS else
              f"word ptr es:[di+{int(f.group(1) or 0) + 2}]" if f and "P" in _m.CALLEE_PUSHES.get(_next_callee(out, i), []) else None)
        x = _m._parse_all(out[i + 1:i + 5])
        if hi and x and len(x) == 4 and x[0] == ("add", ["dx", "ax"]) \
                and x[1][0] in ("add", "sub") and x[1][1][0] == "dx" and re.fullmatch(r"\d+", x[1][1][1]) \
                and x[2] == ("push", [hi]) and x[3] == ("push", ["dx"]) \
                and _es_di_free(out, i + 5) and _m.dead(out, i + 5, {"dx", "ax"}):
            # `P^[Index]` of a far-pointer table (global, local or field) with a constant bias: Delphi indexes in DI
            k = (int(x[1][1][1]) if x[1][0] == "add" else -int(x[1][1][1])) & 0xFFFF
            out[i:i + 5] = [f"\tles\tdi,dword ptr {src.removeprefix('word ptr ')}", "\tadd\tdi,ax",
                            f"\tdb\t81h,0C7h,{k & 0xFF},{k >> 8}", "\tpush\tes", "\tpush\tdi"]
            i += 5
            continue
        g = re.fullmatch(r"word ptr DGROUP:(\w+)\[di\+2\]", w[0][1][0]) if w[0] and w[0][0] == "push" else None
        if g and g.group(1) in _m.FAR_ARRAYS and w[1] == ("push", [f"word ptr DGROUP:{g.group(1)}[di]"]) \
                and _next_callee(out, i + 2) not in _m.VALUE_CALLEES and _m.dead(out, i + 2, {"di", "es"}):
            # element of a far-pointer array passed on: Delphi loads it with `les di, A[di]`
            out[i:i + 2] = [f"\tles\tdi,dword ptr DGROUP:{g.group(1)}[di]", "\tpush\tes", "\tpush\tdi"]
            i += 3
            continue
        g = re.fullmatch(r"word ptr DGROUP:(\w+)\+(\d+)", w[0][1][0]) if w[0] and w[0][0] == "push" else None
        k = int(g.group(2)) - 2 if g else -1
        if g and g.group(1) in _m.FAR_ARRAYS and k >= 0 \
                and w[1] == ("push", [f"word ptr DGROUP:{g.group(1)}" + (f"+{k}" if k else "")]) \
                and _next_callee(out, i + 2) not in _m.VALUE_CALLEES and _es_di_free(out, i + 2):
            # a far-pointer array element at a constant index: `les di, A+k`
            load = f"\tles\tdi,dword ptr DGROUP:{g.group(1)}" + (f"+{k}" if k else "")
            reload = i + 2 < len(out) and out[i + 2] == load  # a virtual call on the element
            out[i:i + 2 + reload] = [load, "\tpush\tes", "\tpush\tdi"]
            i += 3
            continue
        g = re.fullmatch(r"word ptr DGROUP:(\w+)\+2", w[0][1][0]) if w[0] and w[0][0] == "push" else None
        if g and g.group(1) in _m.FAR_GLOBALS and w[1] == ("push", [f"word ptr DGROUP:{g.group(1)}"]) \
                and _next_callee(out, i + 2) not in _m.VALUE_CALLEES and not _named_value(out, i + 2):
            # `P^` to an untyped var parameter: Delphi loads it with les (a value argument stays two words)
            load = f"\tles\tdi,dword ptr DGROUP:{g.group(1)}"
            reload = i + 2 < len(out) and out[i + 2] == load  # a virtual call through the same pointer
            if reload or _es_di_free(out, i + 2):
                out[i:i + 2 + reload] = [load, "\tpush\tes", "\tpush\tdi"]
                i += 3
                continue
        callee = re.search(r"(\w+)$", w[0][1][0]) if w[0] and w[0][0] == "call" else None
        if callee and callee.group(1).upper()[:_m.IDENT] in _m.FAR_RESULTS and w[1] == ("push", ["dx"]) \
                and w[2] == ("push", ["ax"]) and _m.dead(out, i + 3, {"es", "di"}) and _m.REF_CALLEES.get(_next_callee(out, i + 3)) != set():
            # a returned far pointer passed straight on: Delphi moves it into ES:DI (`89 C7` form)
            out[i + 1:i + 3] = ["\tdb\t89h,0C7h", "\tmov\tes,dx", "\tpush\tes", "\tpush\tdi"]
            i += 5
            continue
        seg = re.fullmatch(r"seg (\w+)", w[0][1][0]) if w[0] and w[0][0] == "push" else None
        if seg and w[1] == ("push", [f"offset {seg.group(1)}"]) and _m.dead(out, i + 2, {"ax", "di"}):
            # a procedure value: Delphi loads its far address through DI and AX
            out[i:i + 2] = [f"\tmov\tdi,offset {seg.group(1)}", f"\tmov\tax,seg {seg.group(1)}", "\tpush\tax", "\tpush\tdi"]
            i += 4
            continue
        if w[0] == ("push", ["ds"]) and w[1] and w[1][0] == "push" and w[1][1][0].startswith("offset ") \
                and w[2] and w[3] and w[2][0] == "mov" and w[2][1][0] == "ax" and w[3][:1] == ("add",) \
                and (f2 := frame(w[2][1][1])) is not None and f2 in pointers and _es_di_holds(out, i, f2):
            # then a field's address in the record ES:DI held: Delphi reloads the pointer
            out[i:i + 2] = [f"\tmov\tdi,{w[1][1][0]}", "\tpush\tds", "\tpush\tdi", f"\tles\tdi,d{w[2][1][1]}"]
            i += 4
            continue
        if w[0] == ("push", ["ds"]) and w[1] and w[1][0] == "push" and w[1][1][0].startswith("offset ") \
                and _es_di_free(out, i + 2):
            out[i:i + 2] = [f"\tmov\tdi,{w[1][1][0]}", "\tpush\tds", "\tpush\tdi"]
            i += 3
            continue
        nil_call = w[3] if w[2] == ("push", ["cs"]) else w[2]  # a far routine of the same unit
        if w[0] == w[1] == ("push", ["0"]) and nil_call and nil_call[0] == "call" and _m.dead(out, i + 2, {"ax"}) \
                and _m.CALLEE_PUSHES.get(nil_call[1][0].split()[-1], ["p"])[-1:] == ["p"]:  # a LongInt 0 stays `push 0`
            out[i:i + 2] = ["\txor\tax,ax", "\tpush\tax", "\tpush\tax"]
            i += 3
            continue
        i += 1
    return out


def object_lifetime(lines: list[str]) -> list[str]:
    """`push K; call OBJECTINIT; or al, al` -> `mov di, K; call OBJECTINIT`: System's object constructor entry takes
    the VMT field's offset in DI and answers in the flags. OBJECTDONE, a destructor's exit, takes it the same way."""
    out = "\n".join(lines)
    out = re.sub(r"\tpush\t(\d+)\n(\tcall\tfar ptr OBJECTINIT)\n\tor\tal,al\n", r"\tmov\tdi,\1\n\2\n", out)
    out = re.sub(r"(\tcall\tfar ptr PSTRDIFFER\n)\tor\tal,al\n", r"\1", out)  # System's string compare: ZF
    return re.sub(r"\tpush\t(\d+)\n(\tcall\tfar ptr OBJECTDONE)$", r"\tmov\tdi,\1\n\2", out, flags=re.M).split("\n")


def result_pointer(lines: list[str]) -> list[str]:
    """`F()^.Field`: the result goes straight to ES:DI, which Delphi encodes `89 C7`."""
    out = list(lines)
    for i in range(1, len(out) - 1):
        if (q := _m.parse(out[i - 1])) and q[0] == "call" and _m.parse(out[i]) == ("mov", ["di", "ax"]) and _m.parse(out[i + 1]) == ("mov", ["es", "dx"]):
            out[i] = "\tdb\t89h,0C7h"
    return out


def unstored_with(lines: list[str], frame: int | None) -> list[str]:
    """A compiled frame larger than FRAME: Delphi keeps the `with` pointers in it in ES:DI alone. Drop the stores of
    those nothing reads any more, close the gaps, and lower `enter` to FRAME."""
    at = next((k for k, x in enumerate(lines) if (q := _m.parse(x)) and q[0] == "enter"), None)
    if frame is None or at is None or (size := int(_m._must_parse(lines[at])[1][0])) <= frame:
        return lines
    out = list(lines)
    left = size
    for slot in sorted({int(m[1]) for x in lines if (m := re.fullmatch(r"\tmov\tword ptr \[bp-(\d+)\],di", x))}, reverse=True):
        stores = [("mov", [f"word ptr [bp-{slot}]", "di"]), ("mov", [f"word ptr [bp-{slot - 2}]", "es"])]
        uses = {k for k, x in enumerate(out) if _m.parse(x) and re.search(rf"\bbp\b[^\]]*-({slot}|{slot - 2})\]", x)}
        if left == frame or any(_m.parse(out[k]) not in stores for k in uses):
            continue
        out = [re.sub(r"(\bbp\b[^\]]*-)(\d+)\]", lambda m, _slot=slot: f"{m[1]}{int(m[2]) - 4 * (int(m[2]) > _slot)}]", x)
               for k, x in enumerate(out) if k not in uses]
        left -= 4
    if left != frame:
        raise ValueError(f"FRAME {frame} is below the compiled frame {size}")
    at = next(k for k, x in enumerate(out) if (q := _m.parse(x)) and q[0] == "enter")
    out[at] = f"\tenter\t{frame},{_m._must_parse(out[at])[1][1]}"
    return out


def unspilled_with(lines: list[str]) -> list[str]:
    """Drop `with P^[i]` spill (`[bp-n]`) and `les di` reloads when a conditional jump and no label/call/DI/ES write separate spill and last reload."""
    out = list(lines)
    for i in range(len(out) - 1):
        a, b = _m.parse(out[i]), _m.parse(out[i + 1])
        m = re.fullmatch(r"word ptr \[bp-(\d+)\]", a[1][0]) if a and a[0] == "mov" and a[1][1:] == ["di"] else None
        if not (m and b == ("mov", [f"word ptr [bp-{int(m.group(1)) - 2}]", "es"])):
            continue
        n = int(m.group(1))
        slot = re.compile(rf"\[bp-({n}|{n - 2})\]")
        reload = ("les", ["di", f"dword ptr [bp-{n}]"])
        uses = [k for k in range(len(out)) if k not in (i, i + 1) and slot.search(out[k])]
        plain = i > 0 and re.fullmatch(r"\tles\tdi,dword ptr DGROUP:\w+", out[i - 1]) is not None
        if plain and not uses:
            return unspilled_with([x for k, x in enumerate(out) if k not in (i, i + 1)])
        if not uses or any(_m.parse(out[k]) != reload for k in uses):
            continue
        span = range(i + 2, uses[-1])
        if any(not (q := _m.parse(out[k])) or q[0] == "call"  # a label parses as None
               or (q != reload and q[1] and q[1][0] in ("di", "es")) for k in span if out[k].strip()
               and not out[k].lstrip().startswith(";")):
            continue
        body = [_m.parse(x) for x in out[i + 2:] if x.strip() and not x.lstrip().startswith(";")]
        body = body[:next((k for k, q in enumerate(body) if not q or q[0] in ("call", "ret", "retf")), len(body))]
        if not plain and not any(q and q[0].startswith("j") and q[0] != "jmp" for q in body):
            continue  # a straight-line with body keeps the spill (test_with_temporary_from_indexed_global)
        return [x for k, x in enumerate(out) if k not in (i, i + 1, *uses)]
    return out


def near_element_arg(lines: list[str]) -> list[str]:
    """The address of a near array element passed as a far pointer: Borland builds it in AX
    (`imul ax, I, k; add ax, offset A; push ds; push ax`), Delphi in DI. Needs AX and DI dead."""
    out = list(lines)
    for i in range(len(out) - 3):
        q = _m._parse_all(out[i:i + 4])
        if q and q[0][0] == "imul" and q[0][1][0] == "ax" and len(q[0][1]) == 2 and "," in q[0][1][1] \
                and q[1][0] == "add" and q[1][1][0] == "ax" and q[1][1][1].startswith("offset ") \
                and q[2] == ("push", ["ds"]) and q[3] == ("push", ["ax"]) and _m.dead(out, i + 4, {"ax", "di"}):
            out[i:i + 4] = [f"\timul\tdi,{q[0][1][1]}", f"\tadd\tdi,{q[1][1][1]}", "\tpush\tds", "\tpush\tdi"]
        elif q and q[0][0] == "shl" and q[0][1][0] == "ax" and q[1][0] == "add" and q[1][1][0] == "ax" \
                and q[1][1][1].startswith("offset DGROUP") and q[2:] == [("push", ["ds"]), ("push", ["ax"])] \
                and (load := _m.parse(out[i - 1])) and _m.dead(out, i + 4, {"ax", "di"}):  # rows of a power of two
            if load[0] == "mov" and load[1][0] == "ax" and _m.is_mem(load[1][1]):
                out[i - 1] = f"\tmov\tdi,{load[1][1]}"
                move = []
            elif load[0] in ("inc", "dec") or load == ("xor", ["ah", "ah"]):
                move = ["\tmov\tdi,ax"]
            else:
                continue
            out[i:i + 4] = [*move, f"\tshl\tdi,{q[0][1][1]}", f"\tadd\tdi,{q[1][1][1]}", "\tpush\tds", "\tpush\tdi"]
            return near_element_arg(out)
        elif i > 2 and q and q[0][0] == "imul" and q[0][1][0] == "ax" and "," in q[0][1][1] and q[1][0] == "lea" \
                and q[1][1][0] == "dx" and q[2:] == [("add", ["ax", "dx"]), ("push", ["ax"])] \
                and (seg := i - 3 if (p1 := _m.parse(out[i - 1])) and p1[0] == "cbw" else i - 2) >= 0 and _m.parse(out[seg]) == ("push", ["ss"]) \
                and (ps := _m.parse(out[seg + 1])) and ps[0] == "mov" and _m.dead(out, i + 4, {"ax", "dx", "di"}):  # the segment pushed first
            out[seg:i + 4] = [*out[seg + 1:i], f"\timul\tdi,{q[0][1][1]}", "\tlea\tdi," + q[1][1][1].replace("[bp", "[bp+di"), "\tpush\tss", "\tpush\tdi"]
            return near_element_arg(out)
        elif i + 4 < len(out) and q and q[0][0] == "imul" and q[0][1][0] == "ax" and "," in q[0][1][1] and q[1][0] == "lea" \
                and q[1][1][0] == "dx" and q[2] == ("add", ["ax", "dx"]) and q[3] == ("push", ["ss"]) \
                and _m.parse(out[i + 4]) == ("push", ["ax"]) and _m.dead(out, i + 5, {"ax", "dx", "di"}):  # rows in the frame
            out[i:i + 5] = [f"\timul\tdi,{q[0][1][1]}", "\tlea\tdi," + q[1][1][1].replace("[bp", "[bp+di"), "\tpush\tss", "\tpush\tdi"]
    return out


def indexed_far_arg(lines: list[str]) -> list[str]:
    """Rewrite far-pointer field+offset arg pushes (`mov t, es:[r+k]; add t, x; push`) -> `les r, es:[r+k]; add r, x; push es; push r` (t dead, after `les [bp±n]`/`les G`); for 2D `&P^.T[i][j]`, compute j in DX first."""
    out = list(lines)

    def index_from(i: int) -> int:  # past `mov al|ax,cell; [cbw|cwde;] [shl|imul ax,n]`, or i
        w = [_m.parse(x) or ("", [""]) for x in out[i:i + 3]] + [("", [""])] * 3
        if w[0][0] != "mov" or w[0][1][0] not in ("al", "ax") or not re.fullmatch(r"(byte|word) ptr \[bp[+-]\d+\]", w[0][1][1]):
            return i
        n = 1 + (w[1][0] == "cbw")
        return i + n + (w[n][0] in ("shl", "imul") and w[n][1][0] == "ax")

    for i in range(len(out) - 8):
        les = index_from(i)
        q = _m._parse_all(out[les:les + 3])
        if les == i or not q or len(q) < 3 or [x[0] for x in q] != ["les", "mov", "add"] or q[2][1] != ["dx", "ax"]:
            continue
        r, end = q[0][1][0], index_from(les + 3)
        m = re.fullmatch(rf"word ptr es:\[{r}\+(\d+)\]", q[1][1][1]) if r in ("bx", "di") and q[1][1][0] == "dx" else None
        if m and end > les + 3 and [_m.parse(x) for x in out[end:end + 3]] == [
                ("add", ["dx", "ax"]), ("push", [f"word ptr es:[{r}+{int(m[1]) + 2}]"]), ("push", ["dx"])] \
                and _m.dead(out, end + 3, {"ax", "dx", r, "es"}):
            out[i:end + 3] = [*out[les + 3:end], "\tmov\tdx,ax", *out[i:les + 1], f"\tles\t{r},dword ptr es:[{r}+{m[1]}]",
                              f"\tadd\t{r},ax", f"\tadd\t{r},dx", "\tpush\tes", f"\tpush\t{r}"]
    for i in range(len(out) - 4):
        q = _m._parse_all(out[i:i + 5])
        if not q or [x[0] for x in q] != ["les", "mov", "add", "push", "push"]:
            continue
        r, t = q[0][1][0], q[1][1][0]
        m = re.fullmatch(rf"word ptr es:\[{r}\+(\d+)\]", q[1][1][1]) if r in ("bx", "di") else None
        offset = q[2][1][1] if len(q[2][1]) == 2 else ""
        if m and t in ("ax", "dx") and re.fullmatch(r"dword ptr (\[bp[+-]\d+\]|DGROUP:\w+)", q[0][1][1]) \
                and q[2][1][0] == t and (offset == "ax" != t or re.fullmatch(r"\d+", offset)) \
                and q[3][1] == [f"word ptr es:[{r}+{int(m.group(1)) + 2}]"] \
                and q[4][1] == [t] and _m.dead(out, i + 5, {t, r, "es"}):
            out[i + 1:i + 5] = [f"\tles\t{r},dword ptr es:[{r}+{m.group(1)}]", f"\tadd\t{r},{offset}",
                                "\tpush\tes", f"\tpush\t{r}"]
    # `&(G - 2)[i]` or `G[i].F`, a global pointer: `mov t,G; add t,ax; add|sub t,k; push G+2; push t`
    for i in range(len(out) - 4):
        q = _m._parse_all(out[i:i + 5])
        if not q or [x[0] for x in q] != ["mov", "add", q[2] and q[2][0], "push", "push"] \
                or q[2][0] not in ("add", "sub") or q[0][1][1].removeprefix("word ptr DGROUP:") not in _m.FAR_GLOBALS:
            continue
        t, g = q[0][1][0], _m.split_disp(q[0][1][1])
        if t in ("dx", "bx") and q[1][1] == [t, "ax"] and q[2][1][0] == t and re.fullmatch(r"\d+", q[2][1][1]) \
                and g and _m.split_disp(q[3][1][0]) == (g[0], g[1] + 2) and q[4][1] == [t] and _m.dead(out, i + 5, {"ax", "dx", "bx", "di", "es"}):
            k = int(q[2][1][1]) * (1 if q[2][0] == "add" else -1) & 0xFFFF
            out[i:i + 5] = [f"\tles\tdi,d{q[0][1][1]}", "\tadd\tdi,ax", f"\tdb\t81h,0C7h,{k & 0xFF},{k >> 8}", "\tpush\tes",
                            "\tpush\tdi"]
    return out


def with_pointer_copy(lines: list[str]) -> list[str]:
    """A `with P^` temporary copied from local P through AX:DX, then loaded into ES:DI ->
    Delphi's `les di, P; mov T, di; mov T+2, es` when AX and DX are dead."""
    out = list(lines)
    for i in range(len(out) - 4):
        q = _m._parse_all(out[i:i + 5])
        if not q or [x[0] for x in q] != ["mov"] * 4 + ["les"]:
            continue
        s, s2, t, t2 = (re.fullmatch(r"word ptr \[bp([+-]\d+)\]", x) for x in (q[0][1][1], q[1][1][1], q[2][1][0], q[3][1][0]))
        if s and s2 and t and t2 and [q[0][1][0], q[1][1][0], q[2][1][1], q[3][1][1]] == ["ax", "dx", "ax", "dx"] \
                and int(s2.group(1)) == int(s.group(1)) + 2 and int(t2.group(1)) == int(t.group(1)) + 2 \
                and q[4][1] == ["di", f"dword ptr [bp{int(t.group(1)):+d}]"] and _m.dead(out, i + 5, {"ax", "dx"}):
            out[i:i + 5] = [f"\tles\tdi,dword ptr [bp{int(s.group(1)):+d}]", f"\tmov\t{q[2][1][0]},di",
                            f"\tmov\t{q[3][1][0]},es"]
    return out


def with_copy(body: list[str], part: bool = False) -> list[str]:
    """`With = P;` in the C source, a `with P^` temporary: Delphi copies P through ES:DI where an assignment goes
    through DX:AX. body ends with Borland's code for the statement."""
    q = _m._parse_all(body[-5:])
    if part and q and len(q) == 5 and [y[0] for y in q] == ["mov", "mov", "add", "mov", "mov"] and re.fullmatch(r"\d{3,}", q[2][1][1]):  # `with P^.F`
        low = q[2][1][0]
        load, store = {y[1][0]: y[1][1] for y in q[:2]}, {y[1][1]: y[1][0] for y in q[3:]}
        high = next((x for x in load if x != low), "")
        ends = [_m.split_disp(x) for x in (load.get(low, ""), load.get(high, ""), store.get(low, ""), store.get(high, ""))]
        if _m._all_some(ends) and ends[1] == (ends[0][0], ends[0][1] + 2) and ends[3] == (ends[2][0], ends[2][1] + 2):
            return body[:-5] + [f"\tles\tbx,d{load[low]}", f"\tadd\tbx,{q[2][1][1]}", f"\tmov\t{store[low]},bx", f"\tmov\t{store[high]},es"]
    q4 = _m._parse_all(body[-4:])
    if not q4 or len(q4) < 4 or [y[0] for y in q4] != ["mov"] * 4 or [y[1][0] for y in q4[:2]] != ["ax", "dx"] \
            or [y[1][1] for y in q4[2:]] != ["ax", "dx"]:
        return body
    high, low, to_high, to = (_m.split_disp(y) for y in (q4[0][1][1], q4[1][1][1], q4[2][1][0], q4[3][1][0]))
    if not (high and low and to and to_high and high == (low[0], low[1] + 2) and to_high == (to[0], to[1] + 2)):
        return body
    return body[:-4] + [f"\tles\tbx,d{q4[1][1][1]}", f"\tmov\t{q4[3][1][0]},bx", f"\tmov\t{q4[2][1][0]},es"]


def string_param(lines: list[str]) -> list[str]:
    """`lea ax, [bp-n]; push ax; les di, [bp+m]; push es; push di; call far ptr STRPARAM` -> the inline
    prologue Delphi emits for a value `string` parameter (copy of length byte plus text into the local)."""
    out = list(lines)
    for i in range(len(out) - 5, -1, -1):
        m = [re.fullmatch(p, x) for p, x in zip(
            [r"\tlea\tax,word ptr \[bp-(\d+)\]", r"\tpush\tax", r"\tles\tdi,dword ptr \[bp\+(\d+)\]", r"\tpush\tes",
             r"\tpush\tdi", rf"\tcall\tfar ptr {_m.STRING_PARAM}"], out[i:i + 6])]
        if len(m) == 6 and _m._all_some(m):
            n, k = m[0].group(1), m[2].group(1)
            out[i:i + 6] = ["\tmov\tbx,ss", "\tmov\tes,bx", "\tmov\tbx,ds", "\tcld", f"\tlea\tdi,word ptr [bp-{n}]",
                            f"\tlds\tsi,dword ptr [bp+{k}]", "\tlodsb", "\tstosb", "\tdb\t91h", "\tdb\t30h,0EDh",
                            "\trep\tmovsb", "\tmov\tds,bx"]  # 91 = xchg cx, ax; 30 ED = xor ch, ch (Delphi's encodings)
            after = next((k for k in range(i + 12, len(out)) if _m.parse(out[k])), len(out))
            if out[after:after + 4] == out[i:i + 4]:  # several copies share one setup
                del out[after:after + 4], out[i + 11]
    return out


def record_param(lines: list[str]) -> list[str]:
    """Consecutive `RecordParam` calls -> the inline prologue Delphi emits for value records: one DS save, then a
    `rep movsb` per parameter."""
    out = list(lines)
    copies, start, i = [], None, 0
    while i + 6 < len(out):
        m = [re.fullmatch(p, x) for p, x in zip(
            [r"\tlea\tax,word ptr \[bp-(\d+)\]", r"\tpush\tax", r"\tles\tdi,dword ptr \[bp\+(\d+)\]", r"\tpush\tes",
             r"\tpush\tdi", r"\tpush\t(\d+)", rf"\tcall\tfar ptr {_m.RECORD_PARAM}"], out[i:i + 7], strict=True)]
        if _m._all_some(m):
            start = i if start is None else start
            copies += [f"\tlea\tdi,word ptr [bp-{m[0].group(1)}]", f"\tlds\tsi,dword ptr [bp+{m[2].group(1)}]",
                       f"\tmov\tcx,{m[5].group(1)}", "\trep\tmovsb"]
            i += 7
        elif start is None:
            i += 1
        else:
            break
    if start is not None:
        out[start:i] = ["\tmov\tbx,ss", "\tmov\tes,bx", "\tmov\tbx,ds", "\tcld", *copies, "\tmov\tds,bx"]
    return out


def with_field_pointer(lines: list[str]) -> list[str]:
    """`with P^.F`, stored in a frame temporary: Borland adds F's offset in two word registers, Delphi in ES:DI."""
    out = list(lines)
    for i in range(1, len(out) - 3):  # `with F()^`
        q = _m._parse_all(out[i - 1:i + 3])
        if q and [x[0] for x in q] == ["call", "mov", "mov", "les"] and q[1][1][1] == "ax" and q[2][1][1] == "dx" \
                and (a := _m.split_disp(q[1][1][0])) and _m.split_disp(q[2][1][0]) == (a[0], a[1] + 2) and q[1][1][0].startswith("word ptr [bp-") \
                and q[3][1] == ["di", f"d{q[1][1][0]}"] and _m.WITH_CALL:
            out[i:i + 3] = ["\tdb\t89h,0C7h", "\tmov\tes,dx", f"\tmov\t{q[1][1][0]},di", f"\tmov\t{q[2][1][0]},es"]
    for i in range(len(out) - 6):  # `with G^[Index]`, `with P^.F^[Index]`: the scaled index is in AX
        q = _m._parse_all(out[i:i + 7])
        if not q:
            continue
        if q[0][0] == q[1][0] == "mov" and q[0][1][0] == "dx" and q[1][1][0] == "di":
            q[:2] = q[1::-1]
        if [x[0] for x in q] != ["mov", "mov", "add", "sub", "mov", "mov", "les"] or not re.fullmatch(r"\d+", q[3][1][1]):
            continue
        low, high, ends = q[0][1][0], q[1][1][0], [_m.split_disp(x) for x in (q[0][1][1], q[1][1][1], q[4][1][0], q[5][1][0])]
        if _m._all_some(ends) and q[0][1][1].startswith(("word ptr DGROUP:", "word ptr es:[di")) and q[4][1][0].startswith("word ptr [bp") and high == "dx" \
                and [q[2][1], q[3][1][0], q[4][1][1], q[5][1][1]] == [[low, "ax"], low, low, high] and q[6][1] == [low, f"d{q[4][1][0]}"] \
                and low == "di" and ends[1] == (ends[0][0], ends[0][1] + 2) and ends[3] == (ends[2][0], ends[2][1] + 2) and _m.dead(out, i + 7, {"ax", "dx"}):
            k = -int(q[3][1][1]) & 0xFFFF
            add = f"\tdb\t81h,0C7h,{k & 0xFF},{k >> 8}"
            out[i:i + 7] = [f"\tles\t{low},d{q[0][1][1]}", f"\tadd\t{low},ax", add, f"\tmov\t{q[4][1][0]},{low}", f"\tmov\t{q[5][1][0]},es"]
            return with_field_pointer(out)
    i = 0
    while i + 5 < len(out):
        q = _m._parse_all(out[i:i + 5])
        i += 1
        if not q or [x[0] for x in q] != ["mov", "mov", "add", "mov", "mov"] or not re.fullmatch(r"\d+", q[2][1][1]):
            continue
        (low, source), (high, source2), (added, k), (slot, stored), (slot2, stored2) = (x[1] for x in q)
        ends = [_m.split_disp(x) for x in (source, source2, slot, slot2)]
        if not _m._all_some(ends) or not re.match(r"word ptr (es:\[di|\[bp)", source) or not slot.startswith("word ptr [bp") \
                or [added, stored, stored2] != [low, low, high] or {low, high} != {"ax", "dx"} \
                or ends[1] != (ends[0][0], ends[0][1] + 2) or ends[3] != (ends[2][0], ends[2][1] + 2) \
                or _m.parse(out[i + 4]) != ("les", ["di", f"d{slot}"]) and not _m.dead(out, i + 4, {"es", "di"}) \
                or not _m.dead(out, i + 4, {"ax", "dx"}):
            continue
        out[i - 1:i + 4] = [f"\tles\tdi,d{source}", f"\tdb\t81h,0C7h,{int(k) & 0xFF},{int(k) >> 8}", f"\tmov\t{slot},di",
                            f"\tmov\t{slot2},es"]
        if i + 3 < len(out) and _m.parse(out[i + 3]) == ("les", ["di", f"d{slot}"]):
            del out[i + 3]
    return out


def frame_les_reload(lines: list[str]) -> list[str]:
    """A pointer parameter still in ES:DI since its last load, in straight-line code, is not loaded again."""
    out: list[str] = []
    for x in lines:
        q = _m.parse(x)
        if q and q[0] == "les" and q[1][0] == "di" and q[1][1].startswith("dword ptr [bp+"):
            for y in reversed(out):
                r = _m.parse(y)
                if r == q:
                    break
                if r is None or r[0] in ("call", "ret", "retf", "les", "lds", "rep") or r[0].startswith("j") \
                        or r[1] and r[1][0] in ("di", "es"):
                    out.append(x)
                    break
            else:
                out.append(x)
            continue
        out.append(x)
    return out


def global_les_reload(lines: list[str]) -> list[str]:
    """`if (G^.A = 1) and (G^.B = 2)`: Delphi loads a pointer variable outside the frame again after each conditional
    jump, pushed argument and right operand held in DX, except between the halves of one LongInt. A pointer parameter stays in ES:DI."""
    out: list[str] = []
    load, stale = None, False  # the `les di, G` ES:DI still come from; a jump was passed since
    compared = None
    for x in lines:
        q = _m.parse(x)
        if _m.LABEL.match(x) or q and q[0] in {"call", "ret", "retf", "jmp"} | _m.IMPLICIT:
            load = None
        elif q and load:
            field = next((re.fullmatch(r"word ptr es:\[di([+-]\d+)?\]", o) for o in q[1] if "es:[di" in o), None)
            if stale and "es:[di" in x and q[0] != "les":
                half = field and compared == (q[0], int(field.group(1) or 0) + 2)
                if not half:
                    out.append(load)
                stale = False
            if q[0].startswith("j"):
                stale = True
            elif q[0] == "push" and field:  # the next argument, or the low half of this one
                stale, compared = True, ("push", int(field.group(1) or 0))
            elif q == ("push", ["ax"]):  # an argument computed from a field
                stale, compared = True, None
            elif q[0] == "cmp":
                compared = ("cmp", int(field.group(1) or 0)) if field else None
            elif q == ("mov", ["dx", "ax"]):  # the right operand, held while the left one is formed
                stale, compared = True, None
            if q[0] in ("les", "pop") or q[1] and not _m.is_mem(q[1][0]) and {"es", "di"} & _m.regs_in(q[1][0]) and q[0] != "push" \
                    or q[0] == "mov" and q[1][1] == "es" and q[1][0].startswith("word ptr [bp"):  # a `with` temporary
                load = None
        if q and q[0] == "les" and q[1][0] == "di" and q[1][1].startswith("dword ptr DGROUP:") and "[" not in q[1][1]:
            load, stale, compared = x, False, None
        out.append(x)
    return out


def string_result_reuse(lines: list[str]) -> list[str]:
    """Drop redundant `lea di, T; push ss; push di` immediately after a string function call (caller-pushed result pointer remains on stack for next arg)."""
    out = list(lines)
    i = len(out) - 4
    while i >= 0:
        q = _m.parse(out[i])
        if q and q[0] == "call" and q[1][0].split()[-1] in _m.FILE_STAYS:  # `Read(F, V)`: F waits for ReadEnd while V is stored
            end = next(k for k in range(i + 1, len(out)) if (r := _m.parse(out[k])) and r[0] == "call")
            p2, p1 = _m.parse(out[end - 2]), _m.parse(out[end - 1])
            if p2 and p2[0] == "lea" and p1 and p1[0] == "push" and i >= 4 and _m.parse(out[i - 4]) == ("push", ["ss"]):
                del out[end - 2:end]
                del out[i - 4]
                i -= 2
                continue
            p3 = _m.parse(out[end - 3])
            file = 4 if p3 and p3[0] == "add" else 3  # an enclosing_local, or `lea di` of an own local
            pf = _m.parse(out[end - file])
            if not pf or pf[0] != ("mov" if file == 4 else "lea") or _m.parse(out[end - 2]) != ("push", ["ss"]):
                raise ValueError(f"{q[1][0]}: ReadEnd does not follow")
            del out[end - file:end]
        elif q and q[0] == "call" and q[1][0].split()[-1] in _m.STRING_CALLEES:
            a, b, c = (_m.parse(x) for x in out[i + 1:i + 4])
            if a and a[0] == "lea" and a[1][0] == "di" and b == ("push", ["ss"]) and c == ("push", ["di"]):
                pushed = [_m.parse(out[k]) for k in range(i - 2) if _m.parse(out[k + 1]) == b and _m.parse(out[k + 2]) == c]
                if a in pushed or not any(p and p[0] == "lea" for p in pushed):  # another local is the next argument
                    del out[i + 1:i + 4]
        i -= 1
    return out


def nested_string_result(lines: list[str]) -> list[str]:
    """For `G(..., F(x))` with string function `F`, push `lea di, T; push ss; push di` once instead of Borland's split segment/offset pushes."""
    out = list(lines)
    for i in range(len(out) - 3):  # `F(T, (G(T2), T2))` pushes T2 with its offset loaded first
        q = _m._parse_all(out[i:i + 4])
        if q and q[0][0] == "call" and q[0][1][0].split()[-1] in _m.STRING_CALLEES and q[1][0] == "lea" \
                and q[1][1][0] == "ax" and q[2:] == [("push", ["ss"]), ("push", ["ax"])]:
            out[i + 1:i + 3] = [out[i + 2], out[i + 1]]
    for i in range(len(out) - 3):
        if [_m.parse(x) for x in out[i:i + 2]] != [("push", ["ss"])] * 2:
            continue
        lea = _m.parse(out[i + 2])
        if not (lea and lea[0] == "lea" and lea[1][0] == "ax" and _m.parse(out[i + 3]) == ("push", ["ax"])):
            continue
        chained = list(out)  # `T := T + S` chained on the same temp: Delphi leaves T's address on the stack
        for j in range(i + 4, len(out)):
            q = _m.parse(chained[j]) if j < len(chained) - 3 else None
            if not q or q[0].startswith("j") or q[0] == "ret" or re.match(r"^@", chained[j]):
                break
            if q[0] == "call":
                if q[1][0].split()[-1] not in _m.STRING_CALLEES:
                    if any((px := _m.parse(x)) and px[0] == "call" and px[1][0].split()[-1] in _m.STRING_CALLEES
                           for x in chained[i + 4:j]):
                        break
                    continue  # a call computing the string function's argument
                if [_m.parse(x) for x in chained[j + 1:j + 4]] != [("push", ["ss"]), lea, ("push", ["ax"])]:
                    if _m.parse(chained[j + 1]) == lea and _m.parse(chained[j + 2]) == ("push", ["ax"]) and chained != out:
                        return nested_string_result(chained[:i] + [f"\tlea\tbx,{lea[1][1]}", "\tpush\tss", "\tpush\tbx"]
                                                    + chained[i + 4:j + 1] + chained[j + 3:])
                    break
                del chained[j + 1:j + 4]
        for j in range(i + 4, len(out) - 2):
            q = _m.parse(out[j])
            if q and (q[0].startswith("j") or q[0] == "ret" or re.match(r"^@", out[j])):
                break
            if q and q[0] == "call":
                if q[1][0].split()[-1] not in _m.STRING_CALLEES:
                    continue  # a call computing the string function's argument
                if _m.parse(out[j + 1]) == lea \
                        and _m.parse(out[j + 2]) == ("push", ["ax"]):
                    return nested_string_result(out[:i] + [f"\tlea\tbx,{lea[1][1]}", "\tpush\tss", "\tpush\tbx"]  # BX: rename_bx makes it DI
                                                + out[i + 4:j + 1] + out[j + 3:])
                jmp = _m.parse(out[j + 2])
                at = _m.label_index(out, jmp[1][0].split()[-1]) if jmp and jmp[0] == "jmp" else None
                if jmp and q[1][0].split()[-1] in _m.STRING_CALLEES and _m.parse(out[j + 1]) == lea and at is not None and at > j \
                        and _m.parse(out[at + 1]) == ("push", ["ax"]) and (pa2 := _m.parse(out[at + 2])) and pa2[0] == "call":
                    # the offset push and the outer call are a tail Borland shares with the other arm: this arm
                    # gets its own outer call and jumps past the shared one
                    label = f"@nsr@{sum(x.startswith('@nsr@') for x in out)}"
                    out = out[:at + 3] + [f"{label}:"] + out[at + 3:]
                    target = jmp[1][0].split()[-1]
                    if sum(bool(x.split()) and x.split()[-1] == target for x in out if not _m.LABEL.match(x)) == 1:
                        del out[at]  # this arm was the only jump to the shared tail; the other arm falls through
                        at -= 1
                        j -= j > at
                    return nested_string_result(out[:i] + [f"\tlea\tbx,{lea[1][1]}", "\tpush\tss", "\tpush\tbx"]
                                                + out[i + 4:j + 1] + [out[at + 2], f"\tjmp\tshort {label}"] + out[j + 3:])
                break
    return out


def indexed_pointer_copy(lines: list[str]) -> list[str]:
    """`with P^.Items[I]` on a frame pointer: `mov di,P; mov dx,P+2; add di,..; mov T,di; mov T+2,dx` ->
    `les di,P; add di,..; mov T,di; mov T+2,es`."""
    out = list(lines)
    for i in range(len(out) - 5):
        a, b = _m.parse(out[i]), _m.parse(out[i + 1])
        m = re.fullmatch(r"word ptr \[bp-(\d+)\]", a[1][1]) if a and a[0] == "mov" and a[1][0] == "di" else None
        if not m or b != ("mov", ["dx", f"word ptr [bp-{int(m.group(1)) - 2}]"]):
            continue
        k = i + 2
        while (q := _m.parse(out[k])) and q[0] == "add" and q[1][0] == "di":
            k += 1
        s, t = _m.parse(out[k]), _m.parse(out[k + 1])
        n = re.fullmatch(r"word ptr \[bp-(\d+)\]", s[1][0]) if s and s[0] == "mov" and s[1][1] == "di" else None
        if n and k > i + 2 and t == ("mov", [f"word ptr [bp-{int(n.group(1)) - 2}]", "dx"]) and _m.dead(out, k + 2, {"dx"}):
            out[i:k + 2] = [f"\tles\tdi,dword ptr [bp-{m.group(1)}]",
                             *(f"\tdb\t81h,0C7h,{int(q[1][1])},0" if (q := _m.parse(x)) and q[0] == "add" and re.fullmatch(r"\d+", q[1][1])
                               and int(q[1][1]) < 128 else x for x in out[i + 2:k + 1]), f"\tmov\t{t[1][0]},es"]  # Delphi's imm16
    return out
