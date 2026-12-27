"""LongInt, Word, Double, and Set arithmetic and store rules for `asmopt`."""

from __future__ import annotations

import re

import pas2bcc.asmopt as _m


def long_and_constant(lines: list[str]) -> list[str]:
    """`V and K` on a LongInt: Delphi clears the high word with a word operand, `and dx,0`."""
    out = list(lines)
    for i in range(1, len(out)):
        low = _m.parse(out[i - 1])
        if _m.parse(out[i]) == ("and", ["dx", "0"]) and low and low[0] == "and" and low[1][0] == "ax":
            out[i] = "\tdb\t81h,0E2h,0,0"
    return out


def long_negate(lines: list[str]) -> list[str]:
    """`-L`: Borland's `neg dx; neg ax; sbb dx,0`, Delphi's `not dx; neg ax; sbb dx,-1`."""
    out = list(lines)
    for i in range(len(out) - 2):
        if [_m.parse(x) for x in out[i:i + 3]] == [("neg", ["dx"]), ("neg", ["ax"]), ("sbb", ["dx", "0"])]:
            out[i], out[i + 2] = "\tnot\tdx", "\tsbb\tdx,-1"
    return out


def long_abs(lines: list[str]) -> list[str]:
    """rtl.h's LONG_ABS(Value): Delphi's inline Abs of a LongInt in DX:AX."""
    out: list[str] = []
    for x in lines:
        q = _m.parse(x)
        if q and q[0] == "call" and q[1][0].split()[-1] == "LONG_ABS":
            high, low = _m.parse(out[-2]), _m.parse(out[-1])
            if not (high and low and high[0] == low[0] == "push"):
                raise ValueError("LONG_ABS: operand pushes not found")
            del out[-2:]
            if (high[1][0], low[1][0]) == ("ax", "dx"):  # Borland's other pair
                out.append("\txchg\tax,dx")
            elif (high[1][0], low[1][0]) != ("dx", "ax"):
                out += [f"\tmov\tax,{low[1][0]}", f"\tmov\tdx,{high[1][0]}"]
            here = f"@abs@{next(_m.UNCROSS_LABELS)}"
            out += ["\tor\tdx,dx", f"\tjns\t{here}", "\tnot\tdx", "\tneg\tax", "\tsbb\tdx,-1", f"{here}:"]
        else:
            out.append(x)
    return out


def long_negated(lines: list[str]) -> list[str]:
    """rtl.h's LONG_NEGATED(Value) on a Word: Delphi negates all 32 bits, where Borland drops the high half of a result
    stored in an Integer."""
    out: list[str] = []
    for x in lines:
        q = _m.parse(x)
        if q and q[0] == "call" and q[1][0].split()[-1] == "LONG_NEGATED":
            if [_m.parse(y) for y in out[-2:]] != [("push", ["0"]), ("push", ["ax"])]:
                raise ValueError("LONG_NEGATED: operand not a computed Word")
            out[-2:] = ["\txor\tdx,dx", "\tnot\tdx", "\tneg\tax", "\tsbb\tdx,-1"]
        else:
            out.append(x)
    return out


def double_memory_operands(lines: list[str]) -> list[str]:
    """Delphi loads an integer in memory straight onto the coprocessor's stack; Borland copies it to a temporary first."""
    out: list[str] = []
    for x in lines:
        out.append(x)
        q5 = _m._parse_all(out[-5:])
        if x == "\tfild\tdword ptr [bp-4]" and q5 and len(q5) == 5 and [y[0] for y in q5] == ["mov"] * 4 + ["fild"] \
                and [y[1] for y in q5[2:4]] == [["word ptr [bp-4]", "dx"], ["word ptr [bp-2]", "ax"]] and [y[1][0] for y in q5[:2]] == ["ax", "dx"] \
                and (low := _m.split_disp(q5[1][1][1])) and _m.split_disp(q5[0][1][1]) == (low[0], low[1] + 2) and _m.is_mem(q5[1][1][1]):
            out[-5:] = [f"\tfild\td{q5[1][1][1]}"]
        elif x == "\tfild\tdword ptr [bp-4]" and q5 and len(q5) == 5 and [y[0] for y in q5] == ["mov"] * 4 + ["fild"] \
                and [y[1] for y in q5[2:4]] == [["word ptr [bp-4]", "ax"], ["word ptr [bp-2]", "dx"]] \
                and q5[0][1][1] == "dx" and q5[1][1][1] == "ax" and (low := _m.split_disp(q5[1][1][0])) and _m.split_disp(q5[0][1][0]) == (low[0], low[1] + 2):
            out[-3:] = [f"\tfild\td{q5[1][1][0]}"]  # `(X = E) / ..`: X just stored
        elif x == "\tfild\tword ptr [bp-4]" and len(out) > 2 and (p3 := _m.parse(out[-3])) and _m.parse(out[-2]) == ("mov", ["word ptr [bp-4]", "ax"]) and p3[0] == "mov" \
                and p3[1][0] == "ax" and _m.is_mem(p3[1][1]):
            out[-3:] = [f"\tfild\t{p3[1][1]}"]
    return out


def double_table_element(lines: list[str]) -> list[str]:
    """`Table[Row][Column]` where Row is `% N` in a Double's operand, or a rounded Double: Delphi scales Column and saves
    it before it computes Row."""
    out = list(lines)
    for i in range(8, len(out)):
        q = _m._parse_all(out[i - 8:i + 1])
        if not q or [x[0] for x in q] != ["call", "shl", "les", "add", "mov", "shl", "add", "fild", "fmul"] or not q[0][1][0].endswith("F_LMOD@") \
                or q[3] != ("add", ["bx", "ax"]) or q[6] != q[3] or q[4][1][0] != "ax" or not q[4][1][1].startswith("word ptr [bp"):
            continue
        words, k = 4, i - 8  # back to the first push of the divisor
        while words and k and (r := _m.parse(out[k - 1])) and r[0][0] != "j":
            k -= 1
            words += {"push": -1, "pop": 1, "call": 4}.get(r[0], 0)
            if r[0] == "call" and r[1][0].split()[-1] not in LONG_RIGHT_FIRST:
                break
        if not words:
            out[k:i - 1] = [*out[i - 4:i - 2], "\tpush\tax", *out[k:i - 4], "\tpop\tax", out[i - 2]]
    for i in range(7, len(out)):  # Row is a rounded Double
        q = _m._parse_all(out[i - 7:i + 1])
        if q and [x[0] for x in q] == ["fld", "call", "imul", "les", "add", "mov", "shl", "add"] and q[1][1][0].endswith("F_FTOL@") \
                and q[4] == q[7] == ("add", ["bx", "ax"]) and q[5][1][0] == "ax" and q[5][1][1].startswith("word ptr [bp"):
            out[i - 7:i + 1] = [*out[i - 2:i], "\tpush\tax", *out[i - 7:i - 2], "\tpop\tax", out[i]]
    return out


def double_statements(lines: list[str], frame: int | None) -> list[str]:
    """Double expressions as Delphi compiles them: a wait after every stored variable, a divisor in memory loaded for
    System's division, and a comparison whose status word lies in the high half of the LongInt temporary loaded before."""
    out: list[str] = []
    temporary = 0
    for k, x in enumerate(lines):
        q, last = _m.parse(x), _m.parse(out[-1]) if out else None
        if last and last[0] == "fstp" and last[1][0].startswith(("qword ptr [bp", "tbyte ptr [bp")) and q != ("fwait", []):
            out.append("\tfwait\t")
        if m := re.fullmatch(r"\tfild\tdword ptr \[bp-(\d+)\]", x):
            temporary = int(m[1])
        if q == ("fdivr", []) and (at := next((j for j in reversed(range(len(out))) if out[j].startswith("\tfld\tdword ptr cs:")), None)) is not None:
            constant = _m._must_parse(out.pop(at))[1][0]  # Borland loads a constant divisor before the dividend
            out += [f"\tfld\t{constant}", "\tcall\tfar ptr SYSDIVIDEBYDOUBLE"]
        elif q == ("fdiv", []) and last and last[0] == "fild":
            out.append("\tcall\tfar ptr SYSDIVIDEBYDOUBLE")
        elif q and q[0] == "fdiv" and len(q[1]) == 1:
            out += [f"\tfld\t{q[1][0]}", "\tcall\tfar ptr SYSDIVIDEBYDOUBLE"]
        elif q and q[0] == "fcomp" and last and last[0] == "fld" and "ptr cs:" in last[1][0] and re.match(r"\tj(n?e)\t", next(
                (y for y in lines[k + 1:] if y.startswith("\tj")), "")):
            out[-1:] = [f"\tfld\t{q[1][0]}", f"\tfcomp\t{last[1][0]}"]
        elif x == "\tfstsw\tword ptr [bp-4]" and temporary:
            out.append(f"\tfstsw\tword ptr [bp-{temporary - 2}]")
        elif x == "\tmov\tax,word ptr [bp-4]" and temporary and (_m.parse(lines[k + 1]) or [""])[0] == "sahf":
            out.append(f"\tmov\tah,byte ptr [bp-{temporary - 3}]")
        else:
            out.append(x)
    if temporary and f"\tenter\t{(frame or 0) + 4},0" in out and not any(_m.parse(x) and re.search(r"\[bp-[1-4]\]", x) for x in out):  # its own temporary is gone
        out = [re.sub(r"\[bp-(\d+)\]", lambda m: f"[bp-{int(m[1]) - 4}]", x) if _m.parse(x) else x for x in out]
        out = [f"\tenter\t{int(px[1][0]) - 4},0" if (px := _m.parse(x)) and px[0] == "enter" else x for x in out]
    return out


def double_temporary(lines: list[str], frame: int | None) -> list[str]:
    """Integer operands of a Double expression pass through a LongInt temporary: Borland's lies above the locals, Delphi's
    below them, at the bottom of FRAME."""
    loads = {x for x in lines if re.fullmatch(r"\t(fild|fiadd|fisub|fisubr|fimul|fidiv|fidivr)\td?word ptr \[bp-4\]", x)}
    uses = [x for x in lines if _m.parse(x) and re.search(r"\[bp-[24]\]", x)]
    at = next((k for k, x in enumerate(lines) if (q := _m.parse(x)) and q[0] == "enter"), None)
    if not loads or frame is None or at is None or any(x not in loads and not re.fullmatch(r"\tmov\tword ptr \[bp-[24]\],\w+", x) for x in uses):
        return lines

    def moved(m: re.Match[str]) -> str:
        slot = int(m[1])
        return f"[bp-{slot - 4 if slot > 4 else frame - 4 + slot}]"
    size = int(_m._must_parse(lines[at])[1][0])
    out = [re.sub(r"\[bp-(\d+)\]", moved, x) if _m.parse(x) else x for x in lines]
    out[at] = f"\tenter\t{min(size, frame)},0"
    k = 0
    while k < len(out) - 2:  # a word already in memory needs no copy
        a, b, c = (_m.parse(x) for x in out[k:k + 3])
        if a and b and c and a[0] == b[0] == "mov" and a[1][0] == b[1][1] == "ax" and _m.is_mem(a[1][1]) and c == ("fild", [b[1][0]]) \
                and b[1][0] == f"word ptr [bp-{frame}]":
            out[k:k + 3] = [f"\tfild\t{a[1][1]}"]
        k += 1
    return out


def double_division(lines: list[str]) -> list[str]:
    """`A / I` on a Double and an integer: Delphi loads the divisor, then the dividend, and calls System's division."""
    out: list[str] = []
    for x in lines:
        q = _m.parse(x)
        if q and q[0] == "fdivr" and out and (_m.parse(out[-1]) or [""])[0] == "fild":
            out += [f"\tfld\t{q[1][0]}", "\tcall\tfar ptr SYSDOUBLEDIVIDE"]
        else:
            out.append(x)
    return out


def system_reals(lines: list[str]) -> list[str]:
    """System's routines for Real and Double take their operands in registers: a LongInt in DX:AX, Doubles on the
    coprocessor's stack. Delphi does not wait after storing an intermediate result."""
    out: list[str] = []
    for x in lines:
        q = _m.parse(x)
        callee = q[1][0].split()[-1] if q and q[0] == "call" else ""
        if callee == "SYSLONGTOREAL":
            (_, (high,)), (_, (low,)) = _m._must_parse(out[-2]), _m._must_parse(out[-1])
            out[-2:] = [] if (high, low) == ("dx", "ax") else [f"\tmov\tax,{low}", f"\tmov\tdx,{high}"]
        elif callee == "SYSSIN":
            if not (_m.parse(out[-3]) == ("sub", ["sp", "8"]) and out[-2].startswith("\tfstp\tqword") and _m.parse(out[-1]) == ("fwait", [])):
                raise ValueError("SYSSIN: operand not on the coprocessor's stack")
            del out[-3:]
        elif q == ("fwait", []) and out[-1].startswith("\tfstp\ttbyte") and _m.parse(out[-2]) != ("sub", ["sp", "10"]) \
                and not re.match(r"\tcall\tfar ptr (?!SYS)", out[-2]):  # a function's result goes to a variable
            continue
        elif q == ("fdivr", []) and out[-1].startswith("\tfld\ttbyte"):
            x = "\tcall\tfar ptr SYSDOUBLEDIVIDE"
        out.append(x)
    return out


def split_add(lines: list[str]) -> list[str]:
    """`/* ADD n SUBTRACT k */` on the routine: `+ n - k` on a LongInt, which Borland folds, as two operations."""
    out: list[str] = []
    for x in lines:
        out.append(x)
        if _m.SPLIT_ADD and _m.parse(x) == ("adc", ["dx", "0"]) and _m.parse(out[-2]) == ("add", ["ax", str(_m.SPLIT_ADD[0] - _m.SPLIT_ADD[1])]):
            out[-2] = f"\tadd\tax,{_m.SPLIT_ADD[0]}"
            out += [f"\tsub\tax,{_m.SPLIT_ADD[1]}", "\tsbb\tdx,0"]
    return out


def pushed_double(lines: list[str]) -> list[str]:
    """A Double or Extended argument: Borland stores it at the slot's distance from BP, Delphi through BX = SP (`mov bx,sp` in its encoding)."""
    out: list[str] = []
    for x in lines:
        if out and _m.parse(out[-1]) in (("sub", ["sp", "8"]), ("sub", ["sp", "10"])) \
                and (m := re.fullmatch(r"\tfstp\t([qt])(word|byte) ptr \[bp-\d+\]", x)):
            out += ["\tdb\t89h,0E3h", f"\tfstp\t{m[1]}{m[2]} ptr ss:[bx]"]
        else:
            out.append(x)
    return out


def long_low_word(lines: list[str]) -> list[str]:
    """rtl.h's LONG_LOW_WORD(Value): Delphi masks both halves of a LongInt variable, where Borland drops the high one."""
    out: list[str] = []
    for x in lines:
        q = _m.parse(x)
        if q and q[0] == "call" and q[1][0].split()[-1] == "LONG_LOW_WORD":
            high, low = _m.parse(out[-2]), _m.parse(out[-1])
            if not (high and low and high[0] == low[0] == "push" and _m.is_mem(high[1][0]) and _m.is_mem(low[1][0])):
                raise ValueError("LONG_LOW_WORD: operand not a variable")
            out[-2:] = [f"\tmov\tax,{low[1][0]}", f"\tmov\tdx,{high[1][0]}", "\tand\tax,0FFFFh", "\tdb\t81h,0E2h,0,0"]
        else:
            out.append(x)
    return out


def set_mask(lines: list[str]) -> list[str]:
    """`E in S` on a one-byte set: Borland shifts the mask, `mov al,1; shl al,cl`, Delphi rotates it."""
    out = list(lines)
    for i in range(1, len(out)):
        if _m.parse(out[i]) == ("shl", ["al", "cl"]) and _m.parse(out[i - 1]) == ("mov", ["al", "1"]):
            out[i] = "\trol\tal,cl"
    return out


def byte_index(lines: list[str]) -> list[str]:
    """`P^.Bytes[I]`: Borland's `les di, P; add di, I`, Delphi's `mov ax, I; les di, P; add di, ax`."""
    out = list(lines)
    for i in reversed(range(len(out) - 1)):
        a, b = _m.parse(out[i]), _m.parse(out[i + 1])
        if a and b and a[0] == "les" and a[1][0] == "di" and b[0] == "add" and b[1][0] == "di" \
                and re.fullmatch(r"word ptr (\[bp[+-]\d+\]|DGROUP:\w+)", b[1][1]) and _m.dead(out, i + 2, {"ax"}):
            out[i:i + 2] = [f"\tmov\tax,{b[1][1]}", out[i], "\tadd\tdi,ax"]
        elif a and b and a[0] == "les" and a[1][0] == "di" and b[0] == "add" and b[1][0] == "di" and i + 2 < len(out) \
                and re.fullmatch(r"word ptr (\[bp[+-]\d+\]|DGROUP:\w+)", b[1][1]) and (c := _m.parse(out[i + 2])) and c[0] == "mov" \
                and re.match(r"byte ptr es:\[di", c[1][0]) and c[1][1] == "al" and _m.dead(out, i + 3, {"ax", "dx"}):
            out[i:i + 3] = ["\tmov\tdl,al", f"\tmov\tax,{b[1][1]}", out[i], "\tadd\tdi,ax", f"\tmov\t{c[1][0]},dl"]  # a call's result
    return out


def set_test(lines: list[str]) -> list[str]:
    """`S[_BX] & _AL` after SysSetMask, inside a larger expression: Borland loads the set's byte over the mask in AL
    (`mov al,S[bx]; and al,al; or al,al`); the mask is meant, and Delphi tests the byte in place."""
    out = list(lines)
    i = 0
    while i + 2 < len(out):
        q = _m.parse(out[i])
        if q and q[0] == "mov" and q[1][0] == "al" and _m.is_mem(q[1][1]) and _m.parse(out[i + 1]) == ("and", ["al", "al"]) \
                and _m.parse(out[i + 2]) == ("or", ["al", "al"]):
            out[i:i + 3] = [f"\ttest\t{q[1][1]},al"]
        i += 1
    return out


def delphi_arith(lines: list[str]) -> list[str]:
    """`add r, -k` -> `sub r, k`; Integer `div 2` as `cwd; sub ax, dx; sar ax, 1` -> `cwd; mov cx, 2; idiv cx`
    (Delphi divides with idiv) where CX is dead."""
    out = list(lines)
    i = 0
    while i < len(out):
        a = _m.parse(out[i])
        b = _m.parse(out[i + 1]) if i + 1 < len(out) else None
        if a and a[0] == "add" and len(a[1]) == 2 and re.fullmatch(r"-\d+", a[1][1]) and a[1][1][1:] not in _m.KEPT_ADDS \
                and not (b and b[0] in ("adc", "sbb", "jc", "jnc", "jb", "jae", "ja", "jbe", "rcl", "rcr", "cmc", "lahf", "pushf")):
            out[i] = f"\tsub\t{a[1][0]},{a[1][1][1:]}"
        if a and b and a[0] == b[0] == "mov" and a[1][1] == b[1][1] == "0" and a[1][0].startswith("word ptr") \
                and b[1][0].startswith("word ptr") and (sa := _m.split_disp(a[1][0])) and (sb := _m.split_disp(b[1][0])) \
                and abs(sb[1] - sa[1]) == 2 and sb[0] == sa[0] \
                and "ax" not in _m.regs_in(a[1][0] + b[1][0]) and _m.dead(out, i + 2, {"ax"}):
            # LongInt := 0 through AX, low word first
            lo, hi = (a[1][0], b[1][0]) if sa[1] <= sb[1] else (b[1][0], a[1][0])
            out[i:i + 2] = ["\txor\tax,ax", f"\tmov\t{lo},ax", f"\tmov\t{hi},ax"]
            i += 3
            continue
        if a == ("cwd", []) and [_m.parse(x) for x in out[i + 1:i + 3]] == [("sub", ["ax", "dx"]), ("sar", ["ax", "1"])] \
                and _m.dead(out, i + 3, {"cx", "dx"}):
            out[i + 1:i + 3] = ["\tmov\tcx,2", "\tidiv\tcx"]
        i += 1
    return out


def divisor_in_cx(lines: list[str]) -> list[str]:
    """Delphi divides by a constant through CX."""
    out = list(lines)
    for i in range(len(out) - 2):
        a, b, c = (_m.parse(x) for x in out[i:i + 3])
        if a and b and c and a[0] == "mov" and a[1][0] in ("bx", "si", "di") and re.fullmatch(r"-?\d+", a[1][1]) \
                and b[0] == "cwd" and c == ("idiv", [a[1][0]]) and _m.dead(out, i + 3, {"cx", a[1][0]}):
            out[i], out[i + 2] = f"\tmov\tcx,{a[1][1]}", "\tidiv\tcx"
    return out


def divide_order(lines: list[str]) -> list[str]:
    """`mov cx, imm; cwd` -> `cwd; mov cx, imm`; after `idiv`, take the remainder through `xchg dx, ax`."""
    out = divisor_in_cx(lines)
    for i in range(len(out) - 1):
        a, b = _m.parse(out[i]), _m.parse(out[i + 1])
        if a and b and a[0] == "mov" and a[1][0] == "cx" and re.fullmatch(r"-?\d+", a[1][1]) and b[0] == "cwd":
            out[i], out[i + 1] = out[i + 1], out[i]
    for i in reversed(range(len(out) - 1)):
        a, b = _m.parse(out[i]), _m.parse(out[i + 1])
        if a and b and a[0] in ("idiv", "div") and b[0] == "mov" and b[1][1:] in (["dl"], ["dx"]) and _m.is_mem(b[1][0]):
            trial = out[:i + 1] + ["\txchg\tdx,ax", f"\tmov\t{b[1][0]},{'al' if b[1][1] == 'dl' else 'ax'}"] + out[i + 2:]
            if _m.dead(trial, i + 3, {"al", "ah", "dl", "dh"}):
                out = trial
    return out


def long_order(lines: list[str]) -> list[str]:
    out = list(lines)
    i = 0
    while i + 1 < len(out):
        if i + 3 < len(out) and _long_copy(out, i):
            i += 4
            continue
        if _swapped_long_copy(out, i):
            continue
        a, b = _m.parse(out[i]), _m.parse(out[i + 1])
        if a and b and a[0] == b[0] == "mov" and len(a[1]) == len(b[1]) == 2:
            side = 0 if _m.is_mem(a[1][0]) else 1
            ma, mb = _m.split_disp(a[1][side]), _m.split_disp(b[1][side])
            other_a, other_b = a[1][1 - side], b[1][1 - side]
            independent = not (_m.regs_in(other_a) & _m.regs_in(b[1][side])) and not (_m.regs_in(other_b) & _m.regs_in(a[1][side])) \
                and (side == 0 or other_a != other_b)
            byte = re.fullmatch(r"[a-d][lh]", other_a) or re.fullmatch(r"[a-d][lh]", other_b) \
                or "byte ptr" in a[1][side] + b[1][side]  # a LongInt's halves are words
            # a LongInt's halves come both from registers or both as constants; one of each is two Word fields
            mixed = (re.fullmatch(r"-?\d+", other_a) is None) != (re.fullmatch(r"-?\d+", other_b) is None) \
                or re.fullmatch(r"[1-9]\d{,3}", other_a) is not None and other_b in (other_a, "0")  # so are equal counts, or N and 0
            if ma and mb and ma[0] == mb[0] and ma[1] == mb[1] + 2 and _m.is_mem(b[1][side]) \
                    and not _m.is_mem(other_a) and not _m.is_mem(other_b) and independent and not byte and not mixed \
                    and not (side == 1 and (c := _m.parse(out[i + 2]) if i + 2 < len(out) else None)
                             and c[0] in ("inc", "dec", "imul") and c[1][0] == other_b):  # two Word parameters
                out[i], out[i + 1] = out[i + 1], out[i]
        i += 1
    return out


def _swapped_long_copy(out: list[str], i: int) -> bool:
    """`mov dx,M; mov ax,M+2; <no AX/DX use>; mov N,dx; mov N+2,ax` with AX/DX dead after:
    Delphi holds the low word in AX. Swaps the two registers over the span."""
    p = _m._parse_all(out[i:i + 2])
    if not (p and p[0][0] == p[1][0] == "mov" and {p[0][1][0], p[1][1][0]} == {"ax", "dx"}):
        return False
    if p[0][1][0] == "ax":
        p.reverse()
    lo, hi = _m.split_disp(p[0][1][1]), _m.split_disp(p[1][1][1])
    if not (lo and hi and lo[0] == hi[0] and hi[1] == lo[1] + 2) or _m.regs_in(p[0][1][1]) & {"ax", "dx"}:
        return False
    for j in range(i + 2, min(i + 5, len(out) - 1)):
        s, t = _m.parse(out[j]), _m.parse(out[j + 1])
        if s and t and s[0] == t[0] == "mov" and {s[1][1], t[1][1]} == {"ax", "dx"}:
            if s[1][1] == "ax":
                s, t = t, s
            ls, hs = _m.split_disp(s[1][0]), _m.split_disp(t[1][0])
            if ls and hs and ls[0] == hs[0] and hs[1] == ls[1] + 2 and _m.dead(out, j + 2, {"ax", "dx"}):
                swap = {"ax": "dx", "dx": "ax"}
                for k in (i, i + 1, j, j + 1):
                    out[k] = re.sub(r"\b(ax|dx)\b", lambda m, _s=swap: _s[m.group(1)], out[k])
                return True
        if s is None or _m.LABEL.match(out[j]) or _m.regs_in(out[j]) & {"ax", "al", "ah", "dx", "dl", "dh"}:
            return False
    return False


def _long_copy(out: list[str], i: int) -> bool:
    p = _m._parse_all(out[i:i + 4])
    if not p or not all(x[0] == "mov" and len(x[1]) == 2 for x in p):
        return False
    (_, (r1, h)), (_, (r2, lo)), (_, (dh, s1)), (_, (dl, s2)) = p
    hs, ls, dhs, dls = (_m.split_disp(x) for x in (h, lo, dh, dl))
    if not ((r1, r2, s1, s2) == _m.LONG_REGS + _m.LONG_REGS and hs and ls and dhs and dls
            and hs[0] == ls[0] and hs[1] == ls[1] + 2 and dhs[0] == dls[0] and dhs[1] == dls[1] + 2
            and not _m.regs_in(h + lo) & set(_m.LONG_REGS) and _m.dead(out, i + 4, set(_m.LONG_REGS))):
        return False
    out[i:i + 4] = [f"\tmov\tax,{lo}", f"\tmov\tdx,{h}", f"\tmov\t{dl},ax", f"\tmov\t{dh},dx"]
    return True


def boolean_increment(lines: list[str]) -> list[str]:
    """`jcc A; mov ax, 1; jmp B; A: xor ax, ax; B:` -> `mov al, 0; jcc B; inc ax; B:` (Delphi's `B := x op y`).

    Only when AH is dead after B and both labels have no other users: the result is a Boolean in AL.
    """
    out = list(lines)
    i = 0
    while i + 4 < len(out):
        j, one, skip, a, zero = (_m.parse(x) for x in out[i:i + 5])
        la = _m.LABEL.match(out[i + 3])
        if j and j[0] in _m.INVERSE and one == ("mov", ["ax", "1"]) and skip and skip[0] == "jmp" and la \
                and j[1][0].split()[-1] == la.group(1) and zero == ("xor", ["ax", "ax"]) and i + 5 < len(out) \
                and not (i > 1 and re.search(r"\bLONG_(GREATER|AT_LEAST)$", out[i - 2])):
            lb = _m.LABEL.match(out[i + 5])
            target = skip[1][0].split()[-1]
            others = [x for k, x in enumerate(out) if k not in (i, i + 2) and _m.parse(x)
                      and re.search(rf"(?<![\w@])({re.escape(la.group(1))}|{re.escape(target)})(?![\w@])", x)]
            if lb and lb.group(1) == target and not others and (_m.dead(out, i + 6, {"ah"})
                    or i + 6 < len(out) and _m.parse(out[i + 6]) == ("push", ["ax"])):  # a Boolean argument is a byte
                out[i:i + 5] = ["\tmov\tal,0", f"\t{j[0]}\t{target}", "\tinc\tax"]
                continue
        i += 1
    return out


def idioms(lines: list[str]) -> list[str]:
    """`mov r, m; imul r, r, k` -> `imul r, m, k`; `mov ah, 0` -> `xor ah, ah` where flags are dead;
    `xor ax, ax; les r, m` -> `les r, m; xor ax, ax` (Delphi loads the address before the nil it stores)."""
    out = list(lines)
    for k in range(len(out) - 1):
        a, b = _m.parse(out[k]), _m.parse(out[k + 1])
        if a == ("xor", ["ax", "ax"]) and b and b[0] == "les" and "ax" not in _m.regs_in(" ".join(b[1])):
            out[k], out[k + 1] = out[k + 1], out[k]
    i = 0
    while i < len(out):
        a = _m.parse(out[i])
        b = _m.parse(out[i + 1]) if i + 1 < len(out) else None
        c = _m.parse(out[i + 2]) if i + 2 < len(out) else None
        if a and a[0] == "mov" and a[1][0] == "ax" and b and b[0] == "mov" and b[1][0] not in _m.BYTE_PARTS["ax"] \
                and not re.search(r"\bax\b", b[1][1]) and c and c[0] == "imul" and c[1][0] == "ax" \
                and c[1][1].startswith("ax,"):
            # one independent load between them (Borland hoists it): Delphi multiplies first
            out[i:i + 3] = [out[i + 1], out[i], out[i + 2]]
            continue
        if a and a[0] == "mov" and a[1][0] == "ax" and _m.is_mem(a[1][1]) and b and b[0] == "mov" and b[1][1] == "ax" \
                and _m.is_mem(b[1][0]) and c and c[0] == "imul" and c[1][0] == "ax" and c[1][1].startswith("ax,"):
            # the value is stored, then scaled: Delphi reads it again
            out[i:i + 3] = [out[i], out[i + 1], f"\timul\tax,{a[1][1]},{c[1][1].split(',', 1)[1]}"]
            i += 2
            continue
        if a and b and a[0] == "mov" and a[1][0] in _m.WORD_REGS and b[0] == "imul" \
                and b[1][0] == a[1][0] and b[1][1].startswith(a[1][0] + ",") \
                and (_m.is_mem(a[1][1]) or a[1][1] == "ax" and _m.dead(out, i + 2, {"ax"})):
            out[i:i + 2] = [f"\timul\t{a[1][0]},{a[1][1]},{b[1][1].split(',', 1)[1]}"]
            continue
        if a and b and a[0] == "imul" and a[1][0] == "ax" and a[1][1].startswith("ax,") and b[0] == "mov" \
                and b[1] in (["bx", "ax"], ["di", "ax"]) and _m.dead(out, i + 2, {"ax"}):
            out[i:i + 2] = [f"\timul\t{b[1][0]},{a[1][1]}"]  # a row index multiplied straight into the index register
            continue
        if a == ("push", ["ss"]) and b and b[0] == "lea" and b[1][0] == "ax" and i + 2 < len(out) \
                and _m.parse(out[i + 2]) == ("push", ["ax"]) and _m.dead(out, i + 3, {"ax"}) and _m.dead(out, i, {"di"}):
            # far address of a local: Delphi forms the offset in DI
            out[i:i + 3] = [f"\tlea\tdi,{b[1][1]}", "\tpush\tss", "\tpush\tdi"]
            continue
        if a == ("mov", ["ax", "1"]) and b == ("or", ["ax", "ax"]):
            out[i:i + 2] = ["\tmov\tal,1", "\tcmp\tal,0"]  # a one-label `case Byte(1)`
            continue
        if a in (("xor", ["ah", "ah"]), ("mov", ["ah", "0"])) and b == ("or", ["ax", "ax"]) and i + 2 < len(out) \
                and (_m.parse(out[i + 2]) or ("",))[0] in ("je", "jne") and i and (_m.parse(out[i - 1]) or ("", [""]))[1][0] == "al" \
                and _m.dead(out, i + 3, {"ah"}):
            out[i:i + 2] = ["\tcmp\tal,0"]  # a one-label `case` on a Byte: Delphi compares AL, flags identical
            continue
        if a == ("or", ["ax", "ax"]) and b and b[0] == "jl" and i + 3 < len(out) and (c := _m.parse(out[i + 2])) and c[0] == "cmp" \
                and c[1][0] == "ax" and ((d := _m.parse(out[i + 3])) == ("jg", b[1]) or d and d[0] == "jle"):
            out[i] = "\tcmp\tax,0"  # `case` range 0..N, `jle` before another label
            continue
        if a in (("or", ["al", "al"]), ("or", ["ax", "ax"])) and b and b[0] in ("jne", "je"):
            reg = a[1][0]
            at = _m.label_index(out, b[1][0].split()[-1])
            nxt = _m.parse(out[at + 1]) if at is not None and at + 1 < len(out) else None
            after = _m.parse(out[i + 2]) if i + 2 < len(out) else None
            here = _m.LABEL.match(out[i - 1]) if i else None
            arm = [_m.parse(out[k - 1]) for k, x in enumerate(out) if here and k and (q := _m.parse(x)) and q[0] == "jne"
                   and q[1][0].split()[-1] == here.group(1)]  # the test of the arm before
            if any(x and x[0] == "cmp" and x[1][0] == reg for x in (nxt, after, *arm)):
                out[i] = f"\tcmp\t{reg},0"  # a `case` compare chain; flags identical
        w = _m._parse_all(out[i:i + 7])
        if w and len(w) == 7 and [x[0] for x in w] == ["mov", "mov", "neg", "neg", "sbb", "push", "push"] \
                and {w[0][1][0], w[1][1][0]} == {"ax", "dx"} and w[2][1] == ["ax"] and w[3][1] == ["dx"] \
                and w[4][1] == ["ax", "0"] and w[5][1] == ["ax"] and w[6][1] == ["dx"] and _m.dead(out, i + 7, {"al", "dx"}):
            # AH is checked no further: after `mov al, Byte; push ax` its value is a don't-care pad
            src = {w[0][1][0]: w[0][1][1], w[1][1][0]: w[1][1][1]}  # Borland: AX = high, DX = low
            hi, lo = _m.split_disp(src["ax"]), _m.split_disp(src["dx"])
            if hi and lo and hi[0] == lo[0] and hi[1] == lo[1] + 2:
                # LongInt negate: Delphi keeps the low word in AX
                out[i:i + 7] = [f"\tmov\tax,{src['dx']}", f"\tmov\tdx,{src['ax']}", "\tnot\tdx", "\tneg\tax",
                                "\tsbb\tdx,-1", "\tpush\tdx", "\tpush\tax"]
                i += 7
                continue
        if a and b and a[0] == "jg" and b[0] == "jl" and not b[1][0].endswith("@for"):
            # disjoint conditions, so order is free: Delphi tests `jl` first in LongInt compares
            out[i:i + 2] = [out[i + 1], out[i]]
        elif a and b and a[0] in ("jg", "jl") and b[0] == "jne":
            # after `jg` (`jl`) falls through, `jne` branches exactly as `jl` (`jg`): Delphi writes the latter
            out[i + 1] = out[i + 1].replace("jne", "jl" if a[0] == "jg" else "jg", 1)
            i += 2
            continue
        if a and b and a[0] == "mov" and a[1][0] == "al" and _m.is_mem(a[1][1]) and b == ("inc", ["al"]) \
                and _m.dead(out, i + 2, {"ah"}):
            # Byte + 1: Pascal widens to Integer, so Delphi zero-extends and increments AX
            out[i + 1:i + 2] = ["\txor\tah,ah", "\tinc\tax"]
            i += 3
            continue
        if a and b and a[0] == "mov" and a[1][0] == "al" and _m.is_mem(a[1][1]) and b[0] == "add" and b[1][0] == "al" \
                and b[1][1].isdigit() and _m.dead(out, i + 2, {"ah"}):  # Byte + K, likewise
            out[i + 1:i + 2] = ["\txor\tah,ah", f"\tadd\tax,{b[1][1]}"]
            i += 3
            continue
        if a == ("mov", ["ah", "0"]) and _m.flags_dead(out, i + 1):
            out[i] = "\txor\tah,ah"
        q = _m._parse_all(out[i:i + 4]) if i + 4 <= len(out) else None
        if q and q[0][0] == "imul" and len(q[0][1]) == 2 and q[0][1][0] in _m.WORD_REGS \
                and q[1][0] == "mov" and q[1][1][0] == "ax" and q[0][1][0] not in _m.regs_in(q[1][1][1]) \
                and "ax" not in _m.regs_in(q[0][1][1]) and q[2][0] == "shl" and q[2][1][0] == "ax" \
                and q[3] == ("add", [q[0][1][0], "ax"]):
            # scaled row index: Delphi forms the AX term before the `imul`
            out[i:i + 3] = [out[i + 1], out[i + 2], out[i]]
            i += 3
            continue
        i += 1
    return out


LONG_CALL = re.compile(r"far ptr F_L(DIV|MOD|XMUL)@")


def long_div_args(lines: list[str]) -> list[str]:
    """Convert stack-pushed `F_LDIV@`/`F_LMOD@` args to Delphi's register convention (dividend DX:AX, divisor BX:CX) when divisor is unwritten const/mem."""
    out = list(lines)
    i = 0
    while i < len(out):
        q = _m.parse(out[i])
        m = q and q[0] == "call" and LONG_CALL.fullmatch(q[1][0])
        if not m or m.group(1) == "XMUL" or i < 4:
            i += 1
            continue
        dividend = _m._parse_all(out[i - 2:i])
        depth, k = 0, i - 3  # back over what computes the dividend, to the divisor's own two pushes
        while k > 0 and (r := _m.parse(out[k])) and not (depth == 0 and r[0] == "push"):
            if r[0].startswith("j"):
                break
            if r[0] == "call" and not LONG_CALL.fullmatch(r[1][0]):  # a Pascal callee pops its arguments
                args = _m.CALLEE_PUSHES.get(r[1][0].split()[-1])
                if args is None:
                    break
                depth += len(args)
            depth += (r[0] == "pop") - (r[0] == "push")
            k -= 1
        divisor = _m._parse_all(out[k - 1:k + 1])
        if dividend and k == i - 3 and divisor == [("push", ["dx"]), ("push", ["ax"])] and all(x[0] == "push" for x in dividend) \
                and all(x[1][0].startswith("word ptr DGROUP") for x in dividend) and k > 2 and _m.parse(out[k - 2]) == ("cwd", []) \
                and _m.parse(out[k - 3]) in (("mov", ["ah", "0"]), ("xor", ["ah", "ah"])):  # an unsigned Byte divisor
            tail = [out[i].replace("F_LMOD@", "F_LDIV@"), *_m.LONG_REMAINDER] if m.group(1) == "MOD" else [out[i]]
            out[k - 2:i + 1] = ["\txor\tdx,dx", "\tmov\tcx,ax", "\tmov\tbx,dx", f"\tmov\tax,{dividend[1][1][0]}",
                                f"\tmov\tdx,{dividend[0][1][0]}", *tail]
            continue
        if not (dividend and divisor and all(x[0] == "push" for x in dividend + divisor)
                and all(re.fullmatch(r"-?\d+|word ptr .*", x[1][0]) for x in divisor)):
            i += 1
            continue
        high, low = dividend[0][1][0], dividend[1][1][0]
        total = [n for n in range(max(i - 7, k + 1), i - 2) if (r := _m.parse(out[n])) and r[0] != "les"]  # the sum of two variables
        if (high, low) == ("ax", "dx") and [((rn := _m._must_parse(out[n]))[0], rn[1][0]) for n in total[-4:]] == [("mov", "ax"), ("mov", "dx"), ("add", "dx"), ("adc", "ax")] \
                and all(_m.is_mem(_m._must_parse(out[n])[1][1]) for n in total[-4:]):
            for n in total[-4:]:
                out[n] = re.sub(r"\t(ax|dx),", lambda m: "\tdx," if m[1] == "ax" else "\tax,", out[n])
            out[total[-4]], out[total[-3]] = out[total[-3]], out[total[-4]]
            high, low = "dx", "ax"
        load = [] if (high, low) == ("dx", "ax") else [f"\tmov\tax,{low}", f"\tmov\tdx,{high}"]
        load += [f"\txor\t{r},{r}" if v == "0" else f"\tmov\t{r},{v}"
                 for r, v in (("cx", divisor[1][1][0]), ("bx", divisor[0][1][0]))]
        if m.group(1) == "MOD":  # System's divide leaves the remainder in BX:CX
            out[i:i + 1] = [out[i].replace("F_LMOD@", "F_LDIV@"), *_m.LONG_REMAINDER]
        between, first = out[k + 1:i - 2], k - 1
        if all("[bx" in x[1][0] for x in divisor) and any((r := _m.parse(x)) and (r[0] == "call" or r[1] and "bx" in _m.regs_in(r[1][0]) and not _m.is_mem(r[1][0]))
                                                          for x in between):
            # the dividend's code takes BX: the divisor's address is formed after it
            while first > 0 and (r := _m.parse(out[first - 1])) and (r[0] in ("les", "mov", "shl", "add") and r[1][0] == "bx" or r[0] == "lea"):
                first -= 1
                if r[0] in ("les", "mov"):
                    break
            address = [re.sub(r"\bax\b", "cx", x) for x in out[first:k - 1]]
            load[-2:-2] = address
        out[first:i] = between + load
        i = first + 1
    return out


LONG_RIGHT_FIRST = {"LONG_SUM": ("add", "adc"), "LONG_DIFFERENCE": ("sub", "sbb"), "LONG_PRODUCT": "F_LXMUL@",
                    "LONG_QUOTIENT": "F_LDIV@", **dict.fromkeys(("LONG_GREATER", "LONG_AT_LEAST", "LONG_LESS", "LONG_AT_MOST", "LONG_EQUAL"), ("cmp", "cmp"))}


# condition -> the high words' jump where it holds, where it fails; the low words' jumps
LONG_CONDITIONS = {"LONG_GREATER": ("jg", "jl", "ja", "jbe"), "LONG_AT_LEAST": ("jg", "jl", "jae", "jb"),
                   "LONG_LESS": ("jl", "jg", "jb", "jae"), "LONG_AT_MOST": ("jl", "jg", "jbe", "ja")}


def long_right_first(lines: list[str]) -> list[str]:
    """Expand `rtl.h` `LONG_*` right-first helpers: hold computed right LongInt in BX:CX if free else stack; read const/unindexed mem after left."""
    out = list(lines)
    i = 0
    while i < len(out):
        q = _m.parse(out[i])
        name = q[1][0].split()[-1] if q and q[0] == "call" else ""
        if name not in LONG_RIGHT_FIRST or i < 4:
            i += 1
            continue
        depth, k = 0, i - 3
        while k > 0 and (r := _m.parse(out[k])) and not (depth == 0 and r[0] == "push") and not r[0].startswith("j"):
            callee = r[1][0].split()[-1] if r[0] == "call" else ""
            if callee in _m.CALLEE_PUSHES:  # a Pascal callee pops its arguments
                depth += len(_m.CALLEE_PUSHES[callee]) + (_m.parse(out[k - 1]) == ("push", ["cs"]))  # and a far return pops CS
            depth += (r[0] == "pop") - (r[0] == "push")
            k -= 1
        pushes = _m._parse_all((out[k - 1], out[k], out[i - 2], out[i - 1]))
        if not pushes or not all(x[0] == "push" for x in pushes):
            raise ValueError(f"{name}: operand pushes not found")
        high, low, left_high, left_low = (x[1][0] for x in pushes)
        between = out[k + 1:i - 2]
        if (left_high, left_low) == ("ax", "dx"):  # Borland's other pair
            between.append("\txchg\tax,dx")
        elif (left_high, left_low) == ("0", "ax"):
            between.append("\txor\tdx,dx")
        elif (left_high, left_low) != ("dx", "ax"):
            between += ["\txor\tax,ax" if left_low == "0" else f"\tmov\tax,{left_low}",
                        "\txor\tdx,dx" if left_high == "0" else f"\tmov\tdx,{left_high}"]
        op = LONG_RIGHT_FIRST[name]
        if (high, low) == ("ax", "dx"):
            out[k - 1:k + 1] = ["\txchg\tax,dx", "\tpush\tdx", "\tpush\tax"]
            k += 1
            i += 1
            high, low = "dx", "ax"
        if name == "LONG_PRODUCT" and high in ("dx", "0") and low == "ax" and left_low.startswith("word ptr") \
                and all((px := _m.parse(x)) and px[0] == "les" for x in between[:-2]) \
                and (pk2 := _m.parse(out[k - 2])) and (pk2[0] in ("call", "cwd") or pk2 == ("xor", ["dx", "dx"]) or high == "0"):
            # memory times a computed value: the factors change places
            out[k - 1:i + 1] = [*(["\txor\tdx,dx"] if high == "0" else []), *between[:-2], f"\tmov\tcx,{left_low}", f"\tmov\tbx,{left_high}", f"\tcall\tfar ptr {op}"]
            i = k - 1
            continue
        if name == "LONG_SUM" and (high, low) in (("dx", "ax"), ("0", "ax")) and (left_high, left_low) != ("dx", "ax") \
                and (not _m.regs_in(left_low) - {"bp"} or all(
                    (r := _m.parse(x)) and r[1][0] in ("di", "bx") and r[0] in ("les", "mov", "shl", "add")
                    and not _m.regs_in(r[1][1]) - {"bp"} for x in between[:-2])):
            again = len(between) == 3 and i + 1 < len(out) and out[i + 1] == between[0]  # the pointer, still in ES:DI
            out[k - 1:i + 1 + again] = [*(["\txor\tdx,dx"] if high == "0" else []), *between[:-2], f"\tadd\tax,{left_low}", f"\tadc\tdx,{left_high}"]
            i = k - 1
            continue
        late = all(re.fullmatch(r"-?\d+", x) or not _m.regs_in(x) - {"bp"} for x in (high, low))
        pointer = _m.parse(out[k - 2])
        if op == ("cmp", "cmp") and not late and "es:[" in high and "es:[" in low and pointer and pointer[0] == "les" and len(between) == 2 \
                and re.fullmatch(r"word ptr \[bp[+-]\d+\]", left_low):
            late, between = True, [*between, out[k - 2]]  # a frame variable against a field: the pointer is loaded between
            k -= 1
            del out[k - 1]
            i -= 1
        if op == ("cmp", "cmp") and not late and low.startswith("word ptr [bp+di") and any((px := _m.parse(x)) and px[0] == "call" for x in between):
            at = k - 1
            while (r := _m.parse(out[at - 1])) and r[0] in ("les", "mov", "shl", "add") and r[1][0] == "di":
                at -= 1
            if at < k - 1:  # an element of a local array against a call's result: indexed after the call
                pa = _m.parse(out[at])
                kept = re.fullmatch(r"\tmov\tword ptr (\[bp-\d+\]),di", out[at - 2]) if pa and pa[0] == "mov" else None
                load = [f"\tles\tdi,dword ptr {kept[1]}"] if kept else []  # the With pointer, in ES:DI until the call
                late, between = True, [*between[between[:1] == load and bool(load):], *load, *out[at:k - 1]]
                del out[at:k - 1]
                i, k = i - (k - 1 - at), at + 1
        used = {"cx", "bx"}
        if late and isinstance(op, tuple):
            load, right = [], (low, high)
        elif late:
            load = [f"\txor\t{r},{r}" if v == "0" else f"\tmov\t{r},{v}" for r, v in (("cx", low), ("bx", high))]
        else:
            right = ("cx", "bx")
            free = not any((r := _m.parse(x)) and (r[0] == "call" and r[1][0].split()[-1] != "LONG_ABS" or any(_m.regs_in(o) & used for o in r[1])) for x in between)
            if free:
                between = (["\txor\tdx,dx", "\tmov\tcx,ax", "\tmov\tbx,dx"] if (high, low) == ("0", "ax") else
                           [f"\tmov\tcx,{low}", f"\tmov\tbx,{high}"]) + between
                load = []
            else:
                between = (["\txor\tdx,dx", "\tpush\tdx", out[k]] if (high, low) == ("0", "ax") else out[k - 1:k + 1]) + between
                load = ["\tpop\tcx", "\tpop\tbx"]
        if op == ("cmp", "cmp"):
            if (p1 := _m.parse(out[i + 1])) and p1[0] == "mov" and p1[1][1] == "al":  # kept in a Boolean
                yes, end = f"@compare@{next(_m.UNCROSS_LABELS)}", f"@compare@{next(_m.UNCROSS_LABELS)}"
                out[i + 1:i + 1] = ["\tor\tal,al", f"\tjne\tshort {yes}", "\tmov\tal,0", f"\tjmp\tshort {end}", f"{yes}:", "\tmov\tal,1", f"{end}:"]
            skip = 1 if i + 3 < len(out) and _m.parse(out[i + 1]) in (("xor", ["ah", "ah"]), ("mov", ["ah", "0"])) else 0
            test, jump = _m.parse(out[i + 1 + skip]), _m.parse(out[i + 2 + skip])
            if test not in (("or", ["al", "al"]), ("cmp", ["al", "0"]), ("or", ["ax", "ax"]), ("cmp", ["ax", "0"])) \
                    or jump is None or jump[0] not in ("je", "jne"):
                raise ValueError(f"{name}: not a condition: {out[i + 1:i + 4]}")
            target, here = jump[1][0].split()[-1], f"@compare@{next(_m.UNCROSS_LABELS)}"
            true, false = (here, target) if jump[0] == "je" else (target, here)
            if name == "LONG_EQUAL":
                high, low = [f"\tjne\t{false}"], "je" if jump[0] == "jne" else "jne"
            else:
                holds, fails, *lows = LONG_CONDITIONS[name]
                high, low = [f"\t{holds}\t{true}", f"\t{fails}\t{false}"], lows[jump[0] == "je"]
            out[k - 1:i + 3 + skip] = [*between, *load, f"\tcmp\tdx,{right[1]}", *high, f"\tcmp\tax,{right[0]}", f"\t{low}\t{target}", f"{here}:"]
            i = k - 1
            continue
        action = [f"\t{op[0]}\tax,{right[0]}", "\tdb\t1Bh,0D3h" if (op[1], right[1]) == ("sbb", "bx") else f"\t{op[1]}\tdx,{right[1]}"] if isinstance(op, tuple) else [f"\tcall\tfar ptr {op}"]
        held = re.fullmatch(r"\tles\tdi,dword ptr (\[bp-\d+\])", out[i + 1]) if i + 1 < len(out) else None
        if held and isinstance(op, tuple) and f"\tmov\tword ptr {held[1]},di" in out \
                and out[i + 1] == next((x for x in reversed(between) if (r := _m.parse(x)) and (r[0] == "call" or r[1][:1] == ["di"])), ""):
            del out[i + 1]  # a With pointer, still in ES:DI
        out[k - 1:i + 1] = between + load + action  # db: Delphi's `sbb dx,bx` encoding
        i = k - 1
    return out


WORD_RIGHT_FIRST = {"WORD_DIFFERENCE": ["\tpop\tdx", "\tsub\tax,dx"], "WORD_SUM": ["\tpop\tdx", "\tadd\tax,dx"],
                    "WORD_EQUAL": ["\tpop\tdx", "\tcmp\tax,dx"],
                    "INT_REMAINDER": ["\tpop\tcx", "\tcwd", "\tidiv\tcx", "\txchg\tdx,ax"],
                    "INT_QUOTIENT": ["\tpop\tcx", "\tcwd", "\tidiv\tcx"]}


def long_store(lines: list[str]) -> list[str]:
    """rtl.h's LONG_STORE(Value, Dest): the value waits on the stack while the destination is formed, in ES:BX here. The
    column pinned to CX in C is Delphi's DX, which Borland uses for the address."""
    out = list(lines)
    for i, x in enumerate(lines):
        q = _m.parse(x)
        if not (q and q[0] == "call" and q[1][0].split()[-1] == "LONG_STORE"):
            continue
        code = [k for k in range(i) if _m.parse(out[k])]
        high, low = _m._must_parse(out[code[-2]]), _m._must_parse(out[code[-1]])
        field = re.fullmatch(r"add\tax,offset (DGROUP:\w+)([+-]\d+)?", out[code[-3]].strip())
        if high == ("push", ["ds"]) and low == ("push", ["ax"]) and field:  # an element of a table in DGROUP
            at = int(field[2] or 0)
            out[code[-3]:i + 1] = ["\tmov\tbx,ax", "\tpop\tax", "\tpop\tdx", f"\tmov\tword ptr {field[1]}[bx{at:+d}],ax",
                                   f"\tmov\tword ptr {field[1]}[bx{at + 2:+d}],dx"]
            return long_store(out)
        reg, k, adds, disp = low[1][0], len(code) - 3, [], 0
        while (r := _m.parse(out[code[k]])) and r[0] in ("add", "sub") and r[1][0] == reg:
            if re.fullmatch(r"-?\d+", r[1][1]):
                disp += int(r[1][1]) * (1 if r[0] == "add" else -1)
            else:
                adds.append(r[1][1])
            k -= 1
        first = next((n for n in range(k, max(k - 12, 0), -1) if _m._must_parse(out[code[n]])[:1] == ("mov",) and _m._must_parse(out[code[n]])[1][0] == reg), k)
        if first < k and not any(re.search(r"\bbx\b|\bes\b|^\t(?:call|push|pop|les)", out[n]) for n in code[first:-2]):  # AX is formed in between
            for n in code[first + 1:-2]:
                out[n] = re.sub(rf"^\tadd\t{reg},", "\tadd\tbx,", out[n])
            base, k, adds = _m._must_parse(out[code[first]]), first, []
            between = [out[n] for n in code[first + 1:-2] if not re.fullmatch(r"\tadd\tbx,-?\d+", out[n].rstrip())]
        else:
            base, between = _m._must_parse(out[code[k]]), []
        if high[0] != "push" or low[0] != "push" or base[0] != "mov" or base[1][0] != reg or (h := _m.split_disp(high[1][0])) is None \
                or (b := _m.split_disp(base[1][1])) is None or h != (b[0], b[1] + 2):
            raise ValueError("LONG_STORE: destination neither a far pointer in memory nor a table element in DGROUP")
        start = code[k]
        if reg == "dx" and "cx" in adds:
            pin = next(n for n in reversed(code[:k]) if _m._must_parse(out[n])[1][:1] == ["cx"])
            out[pin] = re.sub(r"\bcx\b", "dx", out[pin])
            adds = ["dx" if a == "cx" else a for a in adds]
        value = next(n for n in reversed(range(k)) if _m._must_parse(out[code[n]])[0] == "push")  # its low word
        widened = [_m.parse(out[n]) for n in code[value - 2:value + 1]] == [("mov", ["ah", "0"]), ("push", ["0"]), ("push", ["ax"])]
        out[start:i + 1] = [f"\tles\tbx,d{base[1][1]}", *between, *(f"\tadd\tbx,{a}" for a in reversed(adds)), "\tpop\tax", "\tpop\tdx",
                            f"\tmov\tword ptr es:[bx{disp:+d}],ax", f"\tmov\tword ptr es:[bx{disp + 2:+d}],dx"]
        if widened:  # a Byte
            out[code[value - 1]] = "\txor\tdx,dx\n\tpush\tdx"
            out = "\n".join(out).split("\n")
        return long_store(out)
    return out


def method_store(lines: list[str]) -> list[str]:
    """rtl.h's METHOD_STORE(Dest, Code, Self), Pascal's `Event := Method`: Self waits on the stack while Code is stored."""
    out = list(lines)
    for i, x in enumerate(lines):
        q = _m.parse(x)
        if not (q and q[0] == "call" and q[1][0].split()[-1] == "METHOD_STORE"):
            continue
        code = [k for k in range(i) if _m.parse(out[k])][-8:]
        m = re.fullmatch(r"\tmov\tax,(?P<dest>.+)\n\tadd\tax,(?P<field>\d+)\n\tpush\t(?P<high>.+)\n\tpush\tax\n\tpush\tseg (?P<code>\w+)\n"
                         r"\tpush\toffset (?P=code)\n\tpush\t(?P<top>.+)\n\tpush\t(?P<self>.+)", "\n".join(out[k] for k in code))
        pairs = [(_m.split_disp(m[low]), _m.split_disp(m[high])) for low, high in (("dest", "high"), ("self", "top"))] if m else []
        if not m or any(not low or high != (low[0], low[1] + 2) for low, high in pairs):
            raise ValueError("METHOD_STORE: takes a field behind a pointer, a routine and an object in memory")
        fields = [f"word ptr es:[bx+{int(m['field']) + k}]" for k in (0, 2, 4, 6)]
        out[code[0]:i + 1] = [f"\tles\tbx,d{m['self']}", "\tpush\tes", "\tpush\tbx", f"\tmov\tax,offset {m['code']}", f"\tmov\tdx,seg {m['code']}",
                              f"\tles\tbx,d{m['dest']}", f"\tmov\t{fields[0]},ax", f"\tmov\t{fields[1]},dx",
                              f"\tpop\t{fields[2]}", f"\tpop\t{fields[3]}"]
        return method_store(out)
    return out


def swapped_long(lines: list[str]) -> list[str]:
    """A LongInt Borland loads into AX:DX and changes only in memory operations up to its store: Delphi's DX:AX."""
    out = list(lines)
    swap = {"ax": "dx", "dx": "ax"}
    i = 0
    while i < len(out) - 3:
        i += 1
        a, b = _m.parse(out[i - 1]), _m.parse(out[i])
        if not (a and b and a[0] == b[0] == "mov" and a[1][0] == "dx" and b[1][0] == "ax" and (m := _m.split_disp(a[1][1]))
                and _m.split_disp(b[1][1]) == (m[0], m[1] + 2) and _m.is_mem(a[1][1])):
            continue
        k, changed = i + 1, False
        while k < len(out) and (r := _m.parse(out[k])) and not _m.dead(out, k, {"ax", "dx"}):
            regs = _m.regs_in(" ".join(r[1])) & {"ax", "dx"}
            if regs and (r[0] not in ("mov", "add", "adc", "sub", "sbb", "push", "neg") or len(regs) > 1 or r[0] == "mov" and r[1][0] in regs):
                break
            if not regs and r[0] not in ("mov", "shl", "les", "add", "push"):
                break
            if "ss:" in out[k]:
                break  # an enclosing routine's variable: the `enclosing_` rules
            changed |= r[0] in ("adc", "sbb")  # not a pointer's offset
            k += 1
        else:
            if k < len(out) and changed and _m.parse(out[k]):
                out[i - 1:k] = [re.sub(r"\b(ax|dx)\b", lambda g: swap[g[1]], x) for x in out[i - 1:k]]
                i = k
    return out


def far_factors(lines: list[str]) -> list[str]:
    """A LongInt product of two fields of different pointers: Borland loads the left one into CX:BX and the right one through
    ES:SI into DX:AX. Delphi has the left one in DX:AX, the right one in BX:CX and needs no SI."""
    out = list(lines)
    for i in range(len(out) - 5):
        q = _m._parse_all(out[i:i + 6])
        if q and [x[0] for x in q] == ["mov", "mov", "les", "mov", "mov", "call"] and q[5][1][0].endswith("F_LXMUL@") and q[2][1][0] == "si" \
                and [x[1][0] for x in q[:2]] == ["cx", "bx"] and [x[1][0] for x in q[3:5]] == ["dx", "ax"] \
                and all("es:[bx" in x[1][1] for x in q[:2]) and all("es:[si" in x[1][1] for x in q[3:5]):
            right = [x[1][1].replace("[si", "[di") for x in q[3:5]]
            out[i:i + 5] = [f"\tmov\tax,{q[1][1][1]}", f"\tmov\tdx,{q[0][1][1]}", f"\tles\tbx,{q[2][1][1]}",
                            f"\tmov\tcx,{right[1].replace('[di', '[bx')}", f"\tmov\tbx,{right[0].replace('[di', '[bx')}"]
    return out


def left_before_pointer(lines: list[str]) -> list[str]:
    """`G div P^.F` on LongInts: Borland loads P, then G into DX:AX, then the divisor; Delphi loads G first,
    unless P is indexed."""
    out = list(lines)
    for i in range(len(out) - 4):
        q = _m._parse_all(out[i:i + 5])
        if q and [x[0] for x in q] == ["les", "mov", "mov", "mov", "mov"] and q[0][1][0] == "di" and "di" not in _m.regs_in(q[0][1][1]) \
                and [x[1][0] for x in q[1:]] in (["ax", "dx", "cx", "bx"], ["ax", "dx", "bx", "cx"]) \
                and all(x[1][1].startswith("word ptr DGROUP:") and not _m.regs_in(x[1][1]) for x in q[1:3]) and all("es:[di" in x[1][1] for x in q[3:]):
            out[i:i + 3] = [out[i + 1], out[i + 2], out[i]]
        elif q and q[0][0] == "add" and q[0][1][0] == "di" and q[0][1][1] in ("ax", "dx") and [x[0] for x in q[1:]] == ["mov"] * 4 \
                and [x[1][0] for x in q[1:]] in (["ax", "dx", "cx", "bx"], ["ax", "dx", "bx", "cx"]) \
                and all(x[1][1].startswith("word ptr DGROUP:") and not _m.regs_in(x[1][1]) for x in q[1:3]) and all("es:[di" in x[1][1] for x in q[3:]):
            out[i + 1:i + 5] = [*out[i + 3:i + 5], *out[i + 1:i + 3]]  # the index took AX
        elif q and [x[0] for x in q] == ["mov", "mov", "mov", "xor", "xor"] and [x[1][0] for x in q] == ["cx", "bx", "al", "ah", "dx"] \
                and all("es:[di" in x[1][1] for x in q[:3]) and i + 5 < len(out) and (_m.parse(out[i + 5]) or [""])[0] == "call":  # a Byte times a LongInt
            out[i:i + 5] = [*out[i + 2:i + 5], *out[i:i + 2]]
    return out


def held_divisor(lines: list[str]) -> list[str]:
    """INT_QUOTIENT of a product: Borland keeps the divisor on the stack, Delphi in CX,
    and ES:DI keeps the dividend's pointer."""
    out = list(lines)
    for i in range(len(out) - 3):
        q = [_m.parse(x) for x in out[i:i + 6]]
        k = next((k for k in (2, 3, 4) if k < len(q) and q[k] == ("pop", ["cx"])), None)
        mid = q[1:k] if k else []
        if k and q[0] and q[0][0] == "push" and q[0][1][0].startswith("word ptr") and _m._all_some(mid) \
                and all(x[0] in ("les", "imul", "cwd", "mov") and "cx" not in _m.regs_in(" ".join(x[1])) for x in mid):
            out[i], out[i + k] = f"\tmov\tcx,{q[0][1][0]}", ""
            at = i + k + 1 + (_m.parse(out[i + k + 1]) == ("cwd", []))
            rest = [_m.parse(x) for x in out[at:at + 3]]
            if mid[0][0] == "les" and len(rest) == 3 and rest[2] == mid[0] and rest[0] == ("idiv", ["cx"]) and rest[1] and rest[1][0] == "mov" \
                    and "DGROUP:" in rest[1][1][0]:
                out[at + 2] = ""  # the pop hid that ES:DI still holds the pointer
    return [x for x in out if x]


def global_compared_first(lines: list[str]) -> list[str]:
    """`G >= P^.F` on LongInts: Borland loads the field and compares it with G; Delphi loads G, then compares it with the field."""
    out = list(lines)
    turned = {"jl": "jg", "jg": "jl", "ja": "jb", "jb": "ja", "jae": "jbe", "jbe": "jae"}
    for i in range(len(out) - 7):
        q = _m._parse_all(out[i:i + 8])
        if not (q and [x[0] for x in q[:4]] == ["les", "mov", "mov", "cmp"] and q[6][0] == "cmp"
                and all(x[0] in turned for x in (q[4], q[5], q[7])) and [x[1][0] for x in q[1:4]] == ["ax", "dx", "dx"] and q[6][1][0] == "ax"
                and all("es:[di" in x[1][1] for x in q[1:3]) and all(x[1][1].startswith("word ptr DGROUP:") for x in (q[3], q[6]))):
            continue
        out[i:i + 8] = [f"\tmov\tax,{q[6][1][1]}", f"\tmov\tdx,{q[3][1][1]}", out[i], f"\tcmp\tdx,{q[2][1][1]}",
                        *(f"\t{turned[x[0]]}\t{x[1][0]}" for x in q[4:6]), f"\tcmp\tax,{q[1][1][1]}", f"\t{turned[q[7][0]]}\t{q[7][1][0]}"]
    return out


def stacked_field_value(lines: list[str]) -> list[str]:
    """A LongInt read from memory or just computed and stored in a table (`push hi; push lo; ..; pop ax; pop dx; mov lo, ax;
    mov hi, dx`) travels in BX:CX in Delphi when the destination leaves both free."""
    out = list(lines)
    for i in range(len(out) - 1):
        a, b = _m.parse(out[i]), _m.parse(out[i + 1])
        computed = (a, b) in ((("push", ["dx"]), ("push", ["ax"])), (("push", ["ax"]), ("push", ["dx"])))
        if not (computed or a and b and a[0] == b[0] == "push" and (low := _m.split_disp(b[1][0])) and _m.split_disp(a[1][0]) == (low[0], low[1] + 2)):
            continue
        k = i + 2
        while k < len(out) and (r := _m.parse(out[k])) and r[0] in ("mov", "xor", "shl", "cbw", "imul", "inc", "dec", "les", "add") \
                and not any(_m.regs_in(o) & {"bx", "cx"} for o in r[1]):
            k += 1
        w = [_m.parse(x) for x in out[k:k + 4]]
        if len(w) == 4 and w[:2] == [("pop", ["ax"]), ("pop", ["dx"])] and w[2] and w[3] and w[2][0] == w[3][0] == "mov" \
                and w[2][1][1] == "ax" and w[3][1][1] == "dx" and _m.dead(out, k + 4, {"ax", "bx", "cx", "dx"}):
            assert a is not None and b is not None
            before = out[:i]
            if computed and w[2][1][0].startswith("word ptr es:") and (pm := _m.parse(out[i - 1])) and pm[0] not in ("call", "cwd"):
                continue  # a far destination takes it from the stack
            if a[1] == ["ax"]:  # Borland's other pair: swap the names over the code that set it
                at = i
                while at and (r := _m.parse(before[at - 1])) and r[0] in ("mov", "add", "adc", "sub", "sbb") and r[1][0] in ("ax", "dx") \
                        and not _m.regs_in(" ".join(r[1][1:])) & {"ax", "dx"}:
                    at -= 1
                if at == i:
                    continue
                swap = {"ax": "dx", "dx": "ax"}
                before[at:] = [re.sub(r"\b(ax|dx)\b", lambda g, _s=swap: _s[g[1]], x) for x in before[at:]]
                if [(px[0], px[1][0]) if (px := _m.parse(x)) else None for x in before[at:at + 2]] == [("mov", "dx"), ("mov", "ax")]:
                    before[at:at + 2] = before[at + 1], before[at]
                a, b = b, a
            return stacked_field_value(before + [f"\tmov\tcx,{b[1][0]}", f"\tmov\tbx,{a[1][0]}", *out[i + 2:k],
                                                  f"\tmov\t{w[2][1][0]},cx", f"\tmov\t{w[3][1][0]},bx"] + out[k + 4:])
    return out


def word_right_first(lines: list[str]) -> list[str]:
    """rtl.h's WORD_DIFFERENCE(Right, Left), WORD_SUM, WORD_EQUAL, INT_REMAINDER and INT_QUOTIENT: Delphi keeps the right word on the
    stack over the left. A constant added by WORD_SUM is not folded, not even 0."""
    out = []
    for x in lines:
        q = _m.parse(x)
        if q == ("or", ["ax", "ax"]) and out[-2:] == WORD_RIGHT_FIRST["WORD_EQUAL"]:  # a condition, true on ZF
            out.append("\tturned")
            continue
        if out and out[-1] == "\tturned":
            if not q or q[0] not in ("je", "jne"):
                raise ValueError(f"WORD_EQUAL: not a condition: {x}")
            out[-1] = x.replace(q[0], _m.INVERSE[q[0]])
            continue
        op = WORD_RIGHT_FIRST.get(q[1][0].split()[-1]) if q and q[0] == "call" else None
        if op and q is not None:
            left = _m.parse(out[-1]) if out else None
            if not left or left[0] != "push" or left[1] != ["ax"] and not _m.is_mem(left[1][0]):
                raise ValueError(f"{q[1][0].split()[-1]}: left operand not in AX")
            right = next((k for k in range(len(out) - 2, -1, -1) if not (r := _m.parse(out[k])) or r[0] in ("push", "call")), 0)
            if "WORD_SUM" in q[1][0] and left[1] == ["ax"] and re.fullmatch(r"\tpush\t\d+", out[right]):
                out[right:] = [*out[right + 1:-1], f"\tadd\tax,{out[right].split()[1]}"]
                continue
            out[-1:] = op if left[1] == ["ax"] else [f"\tmov\tax,{left[1][0]}", *op]
        else:
            out.append(x)
    return out


def long_mul_operands(lines: list[str]) -> list[str]:
    """Match Delphi LongInt `*` operand placement: keep `(A/B)*C` left in DX:AX, put `V*K` const in BX:CX, multiply `(V+K)*2` instead of shifting."""
    out = list(lines)
    i = 0
    while i < len(out):
        w7 = _m._parse_all(out[i:i + 7])
        w6 = _m._parse_all(out[i:i + 6])
        w5 = _m._parse_all(out[i:i + 5])
        if w7 and len(w7) >= 7 and w7[6][0] == "call" and w7[6][1][0].endswith("F_LXMUL@") and w7[0] == ("push", ["ax"]) \
                and w7[1] == ("push", ["dx"]) and w7[4] == ("pop", ["cx"]) and w7[5] == ("pop", ["bx"]) \
                and w7[2][0] == w7[3][0] == "mov" and [w7[2][1][0], w7[3][1][0]] == ["dx", "ax"]:
            out[i:i + 6] = [f"\tmov\tcx,{w7[3][1][1]}", f"\tmov\tbx,{w7[2][1][1]}"]
        elif w5 and len(w5) >= 5 and w5[4][0] == "call" and w5[4][1][0].endswith("F_LXMUL@") \
                and w5[0][0] == w5[1][0] == "mov" and [w5[0][1][0], w5[1][1][0]] == ["cx", "bx"] \
                and w5[2] == ("xor", ["dx", "dx"]) and w5[3][0] == "mov" and w5[3][1][0] == "ax" and w5[3][1][1].isdigit():
            out[i:i + 4] = [f"\tmov\tax,{w5[1][1][1]}", f"\tmov\tdx,{w5[0][1][1]}", f"\tmov\tcx,{w5[3][1][1]}", "\txor\tbx,bx"]
        elif w6 and len(w6) >= 6 and [x[0] for x in w6] == ["mov", "mov", "add", "adc", "shl", "rcl"] \
                and [x[1][0] for x in w6] == ["ax", "dx", "dx", "ax", "dx", "ax"] and w6[4][1][1] == w6[5][1][1] == "1" \
                and re.fullmatch(r"-\d+", w6[2][1][1]) and w6[3][1][1] == "-1" and i + 7 < len(out) and _m.parse(out[i + 6]) == ("push", ["ax"]) \
                and _m.parse(out[i + 7]) == ("push", ["dx"]):
            out[i:i + 8] = [f"\tmov\tax,{w6[1][1][1]}", f"\tmov\tdx,{w6[0][1][1]}", f"\tsub\tax,{-int(w6[2][1][1])}", "\tsbb\tdx,0",
                            "\tmov\tcx,2", "\txor\tbx,bx", "\tcall\tfar ptr F_LXMUL@", "\tpush\tdx", "\tpush\tax"]
        i += 1
    return out


def near_long_store(lines: list[str]) -> list[str]:
    """Rewrite byte-indexed near LongInt array stores `A[i] = V` to hold V in BX:CX and index via DI (`mov A[di], cx; mov A[di+2], bx`)."""
    out, hit, i = list(lines), False, -1
    while (i := i + 1) < len(out) - 4:
        w5 = _m._parse_all(out[i:i + 5])
        if not w5 or w5[0][0] != "mov" or w5[0][1][0] not in ("al", "bl") or not _m.is_mem(w5[0][1][1]):
            continue
        index = w5[0][1][1]
        w8 = _m._parse_all(out[i:i + 8])
        if w5[0][1][0] == "bl" and w5[1] == ("mov", ["bh", "0"]) and w5[2][0] == "shl" and w5[2][1][0] == "bx":
            stores, base, n, count = w5[3:5], "bx", w5[2][1][1], 5
        elif w8 and len(w8) == 8 and w8[1] == ("mov", ["ah", "0"]) and w8[2][0] == "shl" and w8[2][1][0] == "ax" \
                and w8[5] == ("mov", ["si", "ax"]) and w8[3][0] == w8[4][0] == "mov" and _m.is_mem(w8[3][1][1]):
            stores, base, n, count = w8[6:8], "si", w8[2][1][1], 8
        else:
            continue
        at = [re.fullmatch(rf"word ptr (DGROUP:\w+)\[{base}([+-]\d+)?\]", x[1][0]) for x in stores]
        if not _m._all_some(at) or any(x[0] != "mov" for x in stores) or at[0].group(1) != at[1].group(1) \
                or int(at[0].group(2) or 0) != int(at[1].group(2) or 0) + 2:
            continue
        high, low = stores[0][1][1], stores[1][1][1]
        before = []
        if base == "bx":
            if {high, low} != {"ax", "dx"} or not _m.dead(out, i + count, {"ax", "bx", "cx", "dx"}):
                continue
            q = _m._parse_all(out[i - 4:i]) if i >= 4 else None
            if low == "dx":  # an add in DX (low), AX: Delphi's roles are the reverse
                if not (q and len(q) == 4 and [x[0] for x in q] in (["mov", "mov", "add", "adc"], ["mov", "mov", "sub", "sbb"])
                        and [x[1][0] for x in q] == ["ax", "dx", "dx", "ax"]):
                    continue
                before = [f"\tmov\tax,{q[1][1][1]}", f"\tmov\tdx,{q[0][1][1]}", f"\t{q[2][0]}\tax,{q[2][1][1]}",
                          f"\t{q[3][0]}\tdx,{q[3][1][1]}"]
            value = ["\tmov\tcx,ax", "\tmov\tbx,dx"]
        else:
            assert w8 is not None
            loads = {x[1][0]: x[1][1] for x in w8[3:5]}
            if set(loads) != {high, low}:
                continue
            value = [f"\tmov\tcx,{loads[low]}", f"\tmov\tbx,{loads[high]}"]
        out[i - len(before):i + count] = before + value + [
            f"\tmov\tal,{index}", "\tmov\tah,0", "\tmov\tdi,ax", f"\tshl\tdi,{n}",
            f"\tmov\t{stores[1][1][0].replace('[' + base, '[di')},cx", f"\tmov\t{stores[0][1][0].replace('[' + base, '[di')},bx"]
        hit = True
    if not hit:
        return out
    if len(re.findall(r"\bsi\b", "\n".join(out))) == 2:
        out = [x for x in out if _m.parse(x) not in (("push", ["si"]), ("pop", ["si"]))]
    return _m.index_through_di(out)


def stored_value_first(lines: list[str]) -> list[str]:
    """`P^[i].F = V` for a variable V: Borland computes the address through AX, then loads V into AX (DX:AX); Delphi
    loads V first, into DL or DX (CL or CX for a map element), or CX (low), BX for four bytes, and stores that."""
    simple = r"(?:byte|word) ptr (?:\[bp[+-]\d+\]|DGROUP:\w+(?:[+-]\d+)?)"
    out = list(lines)
    for i in range(3, len(out) - 1):
        start = _m._index_start(out, i - 1)
        w2 = _m._parse_all(out[i:i + 2])
        if start is None or not w2 or w2[0][0] != "mov" or not re.fullmatch(simple, w2[0][1][-1]):
            continue
        reg, value = w2[0][1]
        field = r"(?:byte|word) ptr es:\[di([+-]\d+)?\]"
        w4 = _m._parse_all(out[i:i + 4])
        if reg in ("al", "ax") and w2[1][0] == "mov" and w2[1][1][1] == reg and re.fullmatch(field, w2[1][1][0]) \
                and _m.dead(out, i + 2, {"ax", "cx", "dx"}):
            to = ("c" if _m._must_parse(out[i - 1])[1][1] == "dx" else "d") + reg[1]  # DX holds a map's column
            reg16 = to[0] + "x"
            if not any(_m.regs_in(line) & _m.BYTE_PARTS[reg16] for line in out[start:i]):
                out[start:i + 2] = [f"\tmov\t{to},{value}"] + out[start:i] + [f"\tmov\t{w2[1][1][0]},{to}"]
        elif w4 and len(w4) == 4 and [x[0] for x in w4] == ["mov"] * 4 and reg == "ax" and w4[1][1][0] == "dx" \
                and re.fullmatch(simple, w4[1][1][1]) and [w4[2][1][1], w4[3][1][1]] == ["ax", "dx"] \
                and re.fullmatch(field, w4[2][1][0]) and re.fullmatch(field, w4[3][1][0]) \
                and _m.dead(out, i + 4, {"ax", "bx", "cx", "dx"}) \
                and not any(_m.regs_in(line) & (_m.BYTE_PARTS["bx"] | _m.BYTE_PARTS["cx"]) for line in out[start:i]):
            out[start:i + 4] = [f"\tmov\tcx,{value}", f"\tmov\tbx,{w4[1][1][1]}"] + out[start:i] \
                + [f"\tmov\t{w4[2][1][0]},cx", f"\tmov\t{w4[3][1][0]},bx"]
    return out


def popped_compare(lines: list[str]) -> list[str]:
    """`F() > G()` on bytes: Borland compares `cmp dl,al` after `pop dx`, Delphi `cmp al,dl` with the jump turned."""
    turned = {"je": "je", "jne": "jne", "jb": "ja", "jae": "jbe", "ja": "jb", "jbe": "jae"}
    out = list(lines)
    for i in range(1, len(out) - 1):
        jump = _m.parse(out[i + 1])
        if _m.parse(out[i]) == ("cmp", ["dl", "al"]) and _m.parse(out[i - 1]) == ("pop", ["dx"]) and jump and jump[0] in turned:
            out[i:i + 2] = ["\tcmp\tal,dl", f"\t{turned[jump[0]]}\t{jump[1][0]}"]
    return out


def byte_below_zero(lines: list[str]) -> list[str]:
    """`B < 0` on a Byte, never true: Borland widens and tests it, Delphi compares it in memory."""
    out: list[str] = []
    for x in lines:
        out.append(x)
        w = _m._parse_all(out[-4:])
        if w and len(w) == 4 and w[3][0] in ("jb", "jae") and w[2] == ("or", ["ax", "ax"]) \
                and w[1] in (("mov", ["ah", "0"]), ("xor", ["ah", "ah"])) and w[0][0] == "mov" and w[0][1][0] == "al" and _m.is_mem(w[0][1][1]):
            out[-4:-1] = [f"\tcmp\t{w[0][1][1]},0"]
    return out


def unsigned_product(lines: list[str]) -> list[str]:
    """A 16-bit product: Borland's one-operand `imul`, Delphi's `mul`; the low word is the same."""
    out = list(lines)
    for i, x in enumerate(out):
        code = _m.parse(x)
        if code and code[0] == "imul" and len(code[1]) == 1 and (code[1][0] in _m.WORD_REGS or code[1][0].startswith("word ptr")) \
                and (code[1][0].startswith("word ptr es:[") or _m.dead(out, i + 1, {"dx"})):
            out[i] = x.replace("imul", "mul", 1)
    return out


def field_zero(lines: list[str]) -> list[str]:
    """`P^[i].F = 0` on a word: Delphi zeroes AX and stores it. A LongInt constant's halves stay immediates; two zeros
    side by side are two Word fields, as a LongInt zero is stored through AX before this rule."""
    constant = [bool((q := _m.parse(x)) and q[0] == "mov" and q[1][0].startswith("word ptr es:") and q[1][1].isdigit()) for x in lines]
    k = 0
    while k < len(lines):  # LongInt constants take two stores, zeros after them are fields of their own
        zeros = constant[k] and k + 1 < len(lines) and constant[k + 1] and _m._must_parse(lines[k])[1][1] == _m._must_parse(lines[k + 1])[1][1] == "0"
        if zeros:
            constant[k] = constant[k + 1] = False
        k += 2 if constant[k] else 1
    out = []
    for k, x in enumerate(lines):
        q = _m.parse(x)
        if q and q[0] == "mov" and q[1][1:] == ["0"] and re.fullmatch(r"word ptr es:\[di([+-]\d+)?\]", q[1][0]) \
                and not constant[k - 1] and not any(constant[k + 1:k + 2]) and _m.dead(lines, k + 1, {"ax"}):
            out += ["\txor\tax,ax", f"\tmov\t{q[1][0]},ax"]
        else:
            out.append(x)
    return out


def remainder_operand(lines: list[str]) -> list[str]:
    """A remainder used as an operand (`A - X % Y`, `H * (F % W)`): Borland leaves it in DX, Delphi moves it to AX and
    back (`xchg dx,ax; mov dx,ax`). Compared with zero it is tested in AX."""
    out = []
    stores: set[int] = set()
    for k, x in enumerate(lines):
        out.append(x)
        q, n = _m.parse(x), _m.parse(lines[k + 1]) if k + 1 < len(lines) else None
        if q and q[0] in ("idiv", "div") and n and n[0] == "mov" and n[1][0] in ("ax", "al") \
                and not _m.dead(lines, k + 1, {"dx"}):
            out += ["\txchg\tdx,ax", "\tmov\tdx,ax"]
        if q == ("or", ["dx", "dx"]) and k and (_m.parse(lines[k - 1]) or ("",))[0] in ("idiv", "div") and _m.dead(lines, k + 1, {"ax", "dx"}):
            out[-1:] = ["\txchg\tdx,ax", "\tor\tax,ax"]  # `X mod Y = 0`
        if q == ("push", ["dx"]) and k and (_m.parse(lines[k - 1]) or ("",))[0] in ("idiv", "div") and _m.dead(lines, k + 1, {"ax", "dx"}):
            out[-1:] = ["\txchg\tdx,ax", "\tpush\tax"]
        if q and q[0] in ("idiv", "div") and n and n[0] == "les" and k + 2 < len(lines) \
                and (s := _m.parse(lines[k + 2])) and s[0] == "mov" and s[1][0].startswith("word ptr es:") and s[1][1] == "dx" \
                and _m.dead(lines, k + 3, {"ax", "dx"}):  # `P^ := X mod Y`
            out.append("\txchg\tdx,ax")
            stores.add(k + 2)
        if k in stores:
            out[-1] = re.sub(r"dx$", "ax", x)
        if len(out) > 2 and x == "\tmov\tax,dx" and (a := _m.parse(out[-2])) and a[0] == "add" and a[1][0] == "dx" \
                and not ({"ax", "dx"} & _m.regs_in(a[1][1])) \
                and (_m.parse(out[-3]) or ("",))[0] in ("idiv", "div") and n and n[0] == "cwd":  # `(X mod Y + A) div Z`
            out[-2:] = ["\txchg\tdx,ax", f"\tadd\tax,{a[1][1]}"]
        if len(out) > 2 and q and q[0] == "mov" and q[1][1:] == ["dx"] and _m.is_mem(q[1][0]) and (a := _m.parse(out[-2])) \
                and a[0] == "add" and a[1][0] == "dx" and not ({"ax", "dx"} & _m.regs_in(a[1][1])) \
                and (_m.parse(out[-3]) or ("",))[0] in ("idiv", "div") \
                and _m.dead(lines, k + 1, {"ax", "dx"}):  # `V := X mod Y + A`
            out[-2:] = ["\txchg\tdx,ax", f"\tadd\tax,{a[1][1]}", f"\tmov\t{q[1][0]},ax"]
        if out[-2:] == ["\tmov\tdx,ax", "\tmov\tax,dx"]:  # the remainder itself, as a `case` selector
            del out[-1 if not _m.dead(lines, k + 1, {"dx"}) else -2:]
    return out


def long_call_compare(lines: list[str]) -> list[str]:
    """A function's LongInt result against a constant with zero halves: Borland tests `or dx,dx`, `or ax,ax`;
    Delphi compares `cmp dx,0`, `cmp ax,0`."""
    out = list(lines)
    for i in range(1, len(out) - 4):
        w = _m._parse_all(out[i - 1:i + 5])
        if w and (w[0][0] == "call" or w[0][0] == "sbb" and w[0][1][0] == "dx") and w[1] in (("or", ["dx", "dx"]), ("cmp", ["dx", "0"])) \
                and {w[2][0], w[3][0]} <= {"jl", "jg", "jne"} and w[4] in (("or", ["ax", "ax"]), ("cmp", ["ax", "0"])) \
                and w[5][0] in ("ja", "jb", "jae", "jbe"):
            out[i], out[i + 3] = "\tcmp\tdx,0", "\tcmp\tax,0"
    return out


def widened_store(lines: list[str]) -> list[str]:
    """A Word stored in a LongInt (`mov hi, 0; mov lo, ax`): Delphi widens it in DX first."""
    out = list(lines)
    for i in range(1, len(out) - 1):
        a, b = _m.parse(out[i]), _m.parse(out[i + 1])
        if not (a and b and a[0] == b[0] == "mov" and a[1][1] == "0" and b[1][1] == "ax" and _m.is_mem(a[1][0])
                and a[1][0].startswith("word ptr")):
            continue
        high, low = _m.split_disp(a[1][0]), _m.split_disp(b[1][0])
        if high and low and high == (low[0], low[1] + 2) and _m.dead(out, i + 2, {"dx"}):
            out[i:i + 2] = ["\txor\tdx,dx", out[i + 1], f"\tmov\t{a[1][0]},dx"]
            return widened_store(out)
    return out


def long_compare_pair(lines: list[str]) -> list[str]:
    """A LongInt compare whose left value Borland holds with the low word in DX (`mov dx, lo; mov ax, hi; cmp ax, ..`):
    the names change places."""
    out = list(lines)
    swap = {"ax": "dx", "dx": "ax"}
    for i in range(len(out) - 6):
        w = _m._parse_all(out[i:i + 7])
        if not (w and [x[0] for x in w[:3]] == ["mov", "mov", "cmp"] and w[5][0] == "cmp"
                and all(x[0] in _m.INVERSE for x in (w[3], w[4], w[6]))):
            continue
        low, high = sorted((w[0], w[1]), key=lambda x: x[1][0] == "ax")
        a, b, c, d = (_m.split_disp(x) for x in (low[1][1], high[1][1], w[5][1][1], w[2][1][1]))
        if [low[1][0], high[1][0], w[2][1][0], w[5][1][0]] == ["dx", "ax", "ax", "dx"] and a and b and c and d \
                and b == (a[0], a[1] + 2) and d == (c[0], c[1] + 2) and _m.dead(out, i + 6, {"ax", "dx"}):
            pair = [re.sub(r"\b(ax|dx)\b", lambda g: swap[g[1]], x) for x in out[i:i + 6]]
            out[i:i + 6] = sorted(pair[:2], key=lambda x: _m._must_parse(x)[1][0] == "dx") + pair[2:]
    return out


def long_compare_order(lines: list[str]) -> list[str]:
    """Order LongInt high-word compare jumps true-first (except Boolean-0/for-loop targets and `@compare@` labels); compare high word with 0 like any constant."""
    out = list(lines)
    for i in range(len(out) - 1):
        if _m.parse(out[i]) == ("or", ["dx", "dx"]) and (_m.parse(out[i + 1]) or ("",))[0] in ("jl", "jg"):
            out[i] = "\tcmp\tdx,0"
    for i in range(1, len(out) - 4):
        h, a, b, c, d = (_m.parse(x) for x in out[i - 1:i + 4])
        m = _m.LABEL.match(out[i + 4])
        if not (h and a and b and c and d and m and h[0] == "cmp" and c[0] == "cmp" and d[0].startswith("j")
                and {a[0], b[0]} == {"jl", "jg"}):
            continue
        after = _m.parse(out[i + 5]) if i + 5 < len(out) else None
        if after == ("xor", ["ax", "ax"]) and (n := _m.parse(out[i + 6])) and n[0] == "mov" and _m.is_mem(n[1][0]):
            after = None  # `X := 0`, a statement
        if b[0] == "jg" and _m.NEGATED_COMPARE and d[0] == "jb":
            continue
        if b[1][0].split()[-1] == m.group(1) and not m.group(1).endswith("@for") and not m.group(1).startswith("@compare@") and after not in (("xor", ["ax", "ax"]), ("mov", ["al", "0"])):
            out[i:i + 2] = [out[i + 1], out[i]]
    for i in range(1, len(out) - 5):  # a false exit out of short range: `jge N; jmp F; N: jg T`
        h, a, leave, b, c = (_m.parse(out[k]) for k in (i - 1, i, i + 1, i + 3, i + 4))
        near = _m.LABEL.match(out[i + 2])
        if h and a and leave and b and c and near and h[0] == c[0] == "cmp" and leave[0] == "jmp" and b[0] in ("jl", "jg") \
                and a[0] == {"jg": "jge", "jl": "jle"}[b[0]] and a[1][0].split()[-1] == near.group(1):
            out[i:i + 4] = [out[i + 3], *out[i:i + 3]]
    return out


def pair_copy_names(lines: list[str]) -> list[str]:
    """A LongInt or pointer copied and compared with its low word in DX (`mov dx, [m]; mov ax, [m+2]; mov [t], dx;
    mov [t+2], ax; cmp ax, ..`): Delphi's low word is AX. Swaps the names up to where neither is read again."""
    out, swap = list(lines), {"ax": "dx", "dx": "ax"}
    for i in range(len(out) - 3):
        a, b = _m.parse(out[i]), _m.parse(out[i + 1])
        if not (a and b and a[0] == b[0] == "mov" and len(a[1]) == len(b[1]) == 2 and a[1][0] == "dx" and b[1][0] == "ax"
                and _m.is_mem(a[1][1]) and (low := _m.split_disp(a[1][1])) and _m.split_disp(b[1][1]) == (low[0], low[1] + 2)):
            continue
        k = i + 2
        while k < len(out) and not _m.dead(out, k, {"ax", "dx"}):
            q = _m.parse(out[k])
            if q is None and not _m.LABEL.match(out[k]):
                k += 1  # a comment
                continue
            jump = q[1][0].split()[-1] if q and q[0] in ("je", "jne", "jz", "jnz") else None
            if _m.LABEL.match(out[k]) or q is None or not (
                    jump and (at := _m.label_index(out, jump)) is not None and _m.dead(out, at, {"ax", "dx"})
                    or q[0] == "mov" and _m.is_mem(q[1][0])
                    or q[0] == "cmp" and q[1][0] in swap and _m.is_mem(q[1][1])):
                k = 0
                break
            k += 1
        if k:
            out[i:k] = [re.sub(r"\b(ax|dx)\b", lambda g: swap[g.group(1)], x) for x in out[i:k]]
    return out


TIMES_SIX = ["shl ax,1", "mov si,ax", "shl ax,1", "add ax,si"]


def long_test(lines: list[str]) -> list[str]:
    """`A - B != 0` on LongInt fields: Borland forms the difference in AX:DX, Delphi in DX:AX.

    A LongInt function result tested against 0 differs only in the encoding of `or ax,dx`."""
    out = list(lines)
    for i in range(1, len(out)):
        if _m.parse(out[i]) == ("or", ["ax", "dx"]) and (q := _m.parse(out[i - 1])) and q[0] == "call":
            out[i] = "\tdb\t09h,0D0h"
    for i in range(len(out) - 5):
        w = _m._parse_all(out[i:i + 6])
        if w and w[4] == ("or", ["dx", "ax"]) and w[5][0] in ("je", "jne") and {w[0][0], w[1][0]} == {"mov"} \
                and {w[0][1][0], w[1][1][0]} == {"ax", "dx"} and w[2][0] == "sub" and w[3][0] == "sbb" \
                and w[2][1][0] == "dx" and w[3][1][0] == "ax" and not {"ax", "dx"} & _m.regs_in(" ".join(q[1][1] for q in w[:4])) \
                and _m.dead(out, i + 6, {"ax", "dx"}):
            low, high = (next(q[1][1] for q in w[:2] if q[1][0] == r) for r in ("dx", "ax"))
            out[i:i + 5] = [f"\tmov\tax,{low}", f"\tmov\tdx,{high}", f"\tsub\tax,{w[2][1][1]}", f"\tsbb\tdx,{w[3][1][1]}", "\tdb\t09h,0D0h"]  # or ax,dx
    return out


def scale_by_six(lines: list[str]) -> list[str]:
    """A value times six or three, `imul ax, X, 6` in Borland's code; Delphi always shifts, through SI (see times_six)."""
    out = list(lines)
    for i, x in enumerate(lines):
        q = _m.parse(x)
        if q and q[0] == "imul" and q[1][0] == "ax" and len(q[1]) == 2 and (m := re.fullmatch(r"(.+),([36])", q[1][1])) \
                and _m.dead(lines, i + 1, {"si"}):
            load = [] if m[1] == "ax" else [f"\tmov\tax,{m[1]}"]
            double = ["\tshl\tax,1"] if m[2] == "6" else []
            out[i] = "\n".join([*load, *double, "\tmov\tsi,ax", "\tshl\tax,1", "\tdb\t01h,0F0h"])
    return "\n".join(out).split("\n")


def part_value(lines: list[str]) -> list[str]:
    """`value_in_si` for a value kept in C's `_SI` by a static routine that `inline_parts` put in its caller."""
    out = list(lines)
    if "\tpush\tsi" in out:
        return out
    for i, x in enumerate(out):
        if not re.match(r"\tmov\tsi,word ptr", x):
            continue
        use = next((k for k in range(i + 1, len(out)) if (q := _m.parse(out[k])) and "si" in _m.regs_in(" ".join(q[1]))), None)
        if use is not None and _m._must_parse(out[use])[1][1:] == ["si"] and not any("bx" in _m.regs_in(y) for y in out[i:use] if _m.parse(y)):
            out[i], out[use] = (re.sub(r"\bsi\b", "bx", out[k]) for k in (i, use))
    for i, x in enumerate(out):  # computed in AX
        if x == "\tmov\tsi,ax" and (use := next((k for k in range(i + 1, len(out)) if (q := _m.parse(out[k])) and "si" in _m.regs_in(" ".join(q[1]))), None)) \
                and _m.parse(out[use]) == ("cmp", ["ax", "si"]) and not any("bx" in _m.regs_in(y) for y in out[i:use] if _m.parse(y)):
            out[i], out[use] = "\tmov\tbx,ax", "\tcmp\tax,bx"
    for i, x in enumerate(out):  # a byte: BL
        if not x.endswith(",`\x10"):
            continue
        at = max((k for k in range(i) if out[k] == "\tmov\tsi,ax"), default=0)
        if at > 1 and out[at - 1] in ("\txor\tah,ah", "\tmov\tah,0") and out[at - 2].startswith("\tmov\tal,") \
                and not any(re.search(r"\bb[xlh]\b", y) for y in out[at + 1:i]):
            out[at - 2:at + 1], out[i] = [out[at - 2].replace("al,", "bl,", 1), "", ""], x[:-2] + "bl"
    return [x for x in out if x]


def times_six(lines: list[str]) -> list[str]:
    """Delphi's index * 6 (`shl ax,1; mov si,ax; shl ax,1; add ax,si`) uses SI as scratch without
    saving it and encodes the add as 01 F0. When SI appears only in those sequences, drop
    Borland's `push si` / `pop si` and emit Delphi's encoding."""
    out = list(lines)
    flat = [" ".join([q[0], ",".join(q[1])]) if (q := _m.parse(x)) else "" for x in out]
    starts = [i for i in range(len(out) - 3) if flat[i:i + 4] == TIMES_SIX]
    covered = {i + k for i in starts for k in (1, 3)}
    uses = {i for i, x in enumerate(out) if _m.parse(x) and "si" in _m.regs_in(x)
            and _m.parse(x) not in (("push", ["si"]), ("pop", ["si"]))}
    if not starts or uses != covered:
        return out
    for i in starts:
        out[i + 3] = "\tdb\t01h,0F0h"  # add ax, si
    return [x for x in out if _m.parse(x) not in (("push", ["si"]), ("pop", ["si"]))]


def indexed_long_store(lines: list[str]) -> list[str]:
    """Rewrite `P^[i] := V` (LongInt V) to load V into CX:BX before computing index in AX and storing `es:[di+a]`, when AX/DX/CX/BX dead after."""
    out = list(lines)
    for i in range(1, len(out) - 5):
        q = _m._parse_all(out[i:i + 6])
        if not q or [x[0] for x in q] != ["les", "add", "mov", "mov", "mov", "mov"]:
            continue
        v = re.fullmatch(r"word ptr \[bp([+-]\d+)\]", q[2][1][1])
        s = re.fullmatch(r"word ptr es:\[di([+-]\d+)?\]", q[4][1][0])
        if not (v and s and q[0][1][0] == "di" and q[1][1] == ["di", "ax"] and q[2][1][0] == "ax"
                and q[3][1] == ["dx", f"word ptr [bp{int(v.group(1)) + 2:+d}]"] and q[4][1][1] == "ax"
                and q[5][1] == [f"word ptr es:[di{int(s.group(1) or 0) + 2:+d}]", "dx"]
                and _m.dead(out, i + 6, {"ax", "dx", "cx", "bx"})):
            continue
        k = i
        while k and (r := _m.parse(out[k - 1])) and r[0] in ("xor", "shl", "cbw", "imul", "dec", "inc") \
                and not any(_m.regs_in(o) & {"cx", "bx", "dx"} for o in r[1]):
            k -= 1
        first = _m.parse(out[k - 1]) if k else None
        if k < i and first and first[0] == "mov" and first[1][0] in ("al", "ax") and not _m.regs_in(first[1][1]) - {"bp"}:
            out[k - 1:i + 6] = [f"\tmov\tcx,{q[2][1][1]}", f"\tmov\tbx,{q[3][1][1]}", *out[k - 1:i + 2],
                                f"\tmov\t{q[4][1][0]},cx", f"\tmov\t{q[5][1][0]},bx"]
    return out


def abs_encoding(lines: list[str]) -> list[str]:
    """Delphi's inline Abs, `cwd; xor ax,dx; sub ax,dx`, encodes the two ALU ops as 31 D0 and 29 D0."""
    out = list(lines)
    for i in range(len(out) - 2):
        if [_m.parse(x) for x in out[i:i + 3]] == [("cwd", []), ("xor", ["ax", "dx"]), ("sub", ["ax", "dx"])]:
            out[i + 1:i + 3] = ["\tdb\t31h,0D0h", "\tdb\t29h,0D0h"]  # xor ax, dx; sub ax, dx
    return out


def constant_minus_long(lines: list[str]) -> list[str]:
    """`G := K - P^.F` (LongInt): Borland builds K in DX:AX swapped (`xor ax,ax; mov dx,K; les;
    sub dx; sbb ax`, then stores DX low and AX high); Delphi loads `mov ax,K; xor dx,dx`,
    subtracts into AX:DX and stores AX low. Needs AX and DX dead."""
    out = list(lines)
    for i in range(len(out) - 6):
        q = _m._parse_all(out[i:i + 7])
        if not q or [x[0] for x in q] != ["xor", "mov", "les", "sub", "sbb", "mov", "mov"]:
            continue
        k = q[1][1][1]
        stores = {q[5][1][1]: q[5][1][0], q[6][1][1]: q[6][1][0]}
        g = stores.get("dx", "")
        if q[0][1] == ["ax", "ax"] and q[1][1][0] == "dx" and re.fullmatch(r"\d+", k) and q[3][1][0] == "dx" \
                and q[4][1][0] == "ax" and g.startswith("word ptr ") and stores.get("ax") == f"{g}+2" \
                and _m.dead(out, i + 7, {"ax", "dx"}):
            out[i:i + 7] = [f"\tmov\tax,{k}", "\txor\tdx,dx", out[i + 2], f"\tsub\tax,{q[3][1][1]}",
                            f"\tsbb\tdx,{q[4][1][1]}", f"\tmov\t{g},ax", f"\tmov\t{g}+2,dx"]
    return out


def long_add_element(lines: list[str]) -> list[str]:
    """`V := V + A[I]` on frame LongInts: Borland computes the index first and holds V's low word in DX; Delphi loads V
    into DX:AX, then the index."""
    out = list(lines)
    swap = {"ax": "dx", "dx": "ax"}
    for i in range(len(out) - 6):
        k = i
        while k < len(out) and (q := _m.parse(out[k])) and q[0] in ("mov", "shl") and q[1][0] == "di" and not _m.regs_in(q[1][1]) - {"bp"}:
            k += 1
        w = _m._parse_all(out[k:k + 6])
        if k == i or not w or len(w) < 6 or [x[0] for x in w] not in (["mov", "mov", "add", "adc", "mov", "mov"],
                                                                            ["mov", "mov", "sub", "sbb", "mov", "mov"]):
            continue
        if [w[0][1][0], w[1][1][0], w[2][1][0], w[3][1][0], w[4][1][1], w[5][1][1]] == ["dx", "ax", "dx", "ax", "dx", "ax"] \
                and all(re.fullmatch(r"word ptr \[bp-\d+\]", x[1][1]) for x in w[:2]) and "bp+di" in w[2][1][1] \
                and _m.dead(out, k + 6, {"ax", "dx"}):
            code = [re.sub(r"\b(ax|dx)\b", lambda g: swap[g[1]], x) for x in out[k:k + 6]]
            out[i:k + 6] = code[:2] + out[i:k] + code[2:]
    return out


def stacked_long_store(lines: list[str]) -> list[str]:
    """A LongInt kept on the stack while its destination's index is computed: Borland pushes and pops the low word
    first (`push ax; push dx; ..; pop ax; mov hi, ax; pop ax; mov lo, ax`), Delphi the high word."""
    out = list(lines)
    for i in range(len(out) - 1):
        if _m.parse(out[i]) != ("push", ["ax"]) or _m.parse(out[i + 1]) != ("push", ["dx"]):
            continue
        depth = 0
        for k in range(i + 2, len(out) - 3):
            q = _m.parse(out[k])
            if q is None and _m.LABEL.match(out[k]) or q and q[0].startswith(("j", "ret")):
                break
            if q and q[0] == "pop" and not depth:
                a, b, c = (_m.parse(x) for x in out[k + 1:k + 4])
                if a and b and c and q[1] == b[1] == ["ax"] and a[0] == c[0] == "mov" and b[0] == "pop" and a[1][1] == c[1][1] == "ax" \
                        and (high := _m.split_disp(a[1][0])) and (low := _m.split_disp(c[1][0])) and high == (low[0], low[1] + 2) \
                        and _m.dead(out, k + 4, {"ax", "dx"}):
                    out[k:k + 4] = ["\tpop\tax", "\tpop\tdx", out[k + 3], f"\tmov\t{a[1][0]},dx"]
                    out[i], out[i + 1] = out[i + 1], out[i]
                break
            if q:
                callee = q[1][0].split()[-1] if q[0] == "call" else ""
                depth += (q[0] == "push") - (q[0] == "pop") - len(_m.CALLEE_PUSHES.get(callee, ()))
    return out


def long_value_first(lines: list[str]) -> list[str]:
    """`P^[I, J] := V` for a computed LongInt V, J's offset pinned to CX in C: Borland keeps V on the stack and in DX,
    Delphi in BX:CX and J's offset in DX. LONG_STORE leaves both halves on the stack."""
    out = list(lines)
    for i in range(1, len(out) - 6):
        if [_m.parse(x) for x in out[i:i + 2]] != [("push", ["dx"]), ("push", ["ax"])] \
                or (_m.parse(out[i - 1]) or ("", [""]))[0] not in ("adc", "sbb") and "\tdb\t1Bh,0D3h" not in out[i - 1]:
            continue
        k = i + 2
        while k < len(out) and (r := _m.parse(out[k])) and r[0] in ("mov", "xor", "shl", "cbw", "imul", "les", "add") \
                and not any(_m.regs_in(o) & {"bx", "cx"} for o in r[1]):
            k += 1
        if [_m.parse(x) for x in out[k:k + 2]] != [("pop", ["ax"]), ("pop", ["dx"])]:
            continue
        low, high = (_m.parse(x) for x in out[k + 2:k + 4])
        if low and high and low[0] == high[0] == "mov" and low[1][1] == "ax" and high[1][1] == "dx" and "es:[di" in low[1][0] \
                and _m.dead(out, k + 4, {"ax", "bx", "cx", "dx"}):
            out[i:k + 4] = ["\tmov\tcx,ax", "\tmov\tbx,dx", *out[i + 2:k], f"\tmov\t{low[1][0]},cx", f"\tmov\t{high[1][0]},bx"]
            return long_value_first(out)
    for i in range(1, len(out) - 4):
        if _m.parse(out[i]) != ("push", ["ax"]) or (_m.parse(out[i - 1]) or ("", [""]))[0] not in ("adc", "sbb", "call"):
            continue
        k = i + 1
        while k < len(out) and (r := _m.parse(out[k])) and r[0] in ("mov", "xor", "shl", "cbw", "imul", "les", "add") \
                and not any(_m.regs_in(o) & {"bx", "dx"} or _m.is_mem(o) and n == 0 for n, o in enumerate(r[1])):
            k += 1
        high, pop, low = (_m.parse(x) for x in out[k:k + 3])
        if high and low and pop == ("pop", ["ax"]) and high[0] == low[0] == "mov" and high[1][1] == "dx" and low[1][1] == "ax" \
                and "es:[di" in low[1][0] and (a := _m.split_disp(low[1][0])) and _m.split_disp(high[1][0]) == (a[0], a[1] + 2) \
                and _m.dead(out, k + 3, {"ax", "bx", "cx", "dx"}):
            out[i:k + 3] = ["\tmov\tcx,ax", "\tmov\tbx,dx", *(re.sub(r"\bcx\b", "dx", x) for x in out[i + 1:k]),
                            f"\tmov\t{low[1][0]},cx", f"\tmov\t{high[1][0]},bx"]
    return out


def long_copy_names(lines: list[str]) -> list[str]:
    """`P^[I] := P^[J]` on LongInts: Borland keeps the value in DX and, over the second index, on the stack; Delphi in
    BX:CX."""
    out = list(lines)
    for i in range(len(out) - 3):
        q = _m._parse_all(out[i:i + 3])
        if not q or q[0][0] != "mov" or q[1][0] != "mov" or q[0][1][0] != "dx" or q[1][1][0] != "ax" \
                or q[2] != ("push", ["ax"]) or "es:[di" not in q[0][1][1] or "es:[di" not in q[1][1][1]:
            continue
        k = i + 3
        while k < len(out) and (r := _m.parse(out[k])) and r[0] in ("mov", "xor", "shl", "cbw", "imul", "dec", "inc", "les", "add") \
                and not any(_m.regs_in(o) & {"cx", "bx", "dx"} for o in r[1]):
            k += 1
        w = _m._parse_all(out[k:k + 3])
        if w and len(w) == 3 and w[0] == ("pop", ["ax"]) and w[1][0] == w[2][0] == "mov" and w[1][1][1] == "dx" \
                and w[2][1][1] == "ax" and "es:[di" in w[1][1][0] and _m.dead(out, k + 3, {"ax", "dx", "cx", "bx"}):
            out[i:k + 3] = [f"\tmov\tcx,{q[0][1][1]}", f"\tmov\tbx,{q[1][1][1]}", *out[i + 3:k],
                            f"\tmov\t{w[1][1][0]},cx", f"\tmov\t{w[2][1][0]},bx"]
            return long_copy_names(out)
    return out


def bool_or_value(lines: list[str]) -> list[str]:
    """Reshape `V := A and (B or C)` / `A and B` boolean materialization to Delphi's `jcc T; mov al,0; jmp E; T: mov al,1`."""
    out = list(lines)
    for i in range(len(out) - 7):
        q = [_m.parse(x) for x in out[i:i + 7]]
        t, f, e = (_m.LABEL.match(out[i + k]) for k in (1, 4, 6))
        if t and f and e and q[0] and q[0][0] in _m.INVERSE and q[0][1][0].split()[-1] == f.group(1) \
                and q[2] == ("mov", ["ax", "1"]) and q[3] and q[3][0] == "jmp" and q[3][1][0].split()[-1] == e.group(1) \
                and q[5] == ("xor", ["ax", "ax"]) and (r := _m.parse(out[i + 7])) and r[0] == "mov" and r[1][1] == "al":
            out[i:i + 7] = [f"\t{_m.INVERSE[q[0][0]]}\t{t.group(1)}", out[i + 4], "\tmov\tal,0", out[i + 3], out[i + 1],
                            "\tmov\tal,1", out[i + 6]]
            continue
        # `A and B`: L is reached by A's jump too, and B's jump now goes to a label of its own
        q, f, e = [_m.parse(x) for x in out[i:i + 5]], _m.LABEL.match(out[i + 3]), _m.LABEL.match(out[i + 5])
        if f and e and q[0] and q[0][0] in _m.INVERSE and q[0][1][0].split()[-1] == f.group(1) and q[1] == ("mov", ["ax", "1"]) \
                and q[2] and q[2][0] == "jmp" and q[2][1][0].split()[-1] == e.group(1) and q[4] == ("xor", ["ax", "ax"]) \
                and (r := _m.parse(out[i + 6])) and r[0] == "mov" and r[1][1] == "al" \
                and sum(bool(p := _m.parse(x)) and p[0].startswith("j") and p[1][0].split()[-1] == f.group(1) for x in out) > 1:
            true = f"@true@{next(_m.UNCROSS_LABELS)}"
            out[i:i + 6] = [f"\t{_m.INVERSE[q[0][0]]}\t{true}", out[i + 3], "\tmov\tal,0", out[i + 2], f"{true}:", "\tmov\tal,1", out[i + 5]]
    return out


def element_long_store(lines: list[str]) -> list[str]:
    """`A[I] := V` on a near LongInt array with a word index, V a variable: Delphi loads V before the index."""
    out = list(lines)
    for i in range(len(out) - 5):
        q = _m._parse_all(out[i:i + 6])
        if q and [x[0] for x in q] == ["mov", "shl", "mov", "mov", "mov", "mov"] and q[0][1][0] == q[1][1][0] == "di" \
                and _m.is_mem(q[0][1][1]) and q[2][1][0] == "ax" and q[3][1][0] == "dx" and q[4][1][1] == "ax" and q[5][1][1] == "dx" \
                and all(re.fullmatch(r"word ptr DGROUP:\w+([+]\d+)?", x[1][1]) for x in q[2:4]) \
                and all(re.match(r"word ptr DGROUP:\w+\[di", x[1][0]) for x in q[4:]):
            out[i:i + 4] = out[i + 2:i + 4] + out[i:i + 2]
    return out


def long_sum_order(lines: list[str]) -> list[str]:
    """`G := G + P^.F` (or -) on LongInts: Borland loads P, then G with its halves in DX and AX exchanged; Delphi loads G into
    DX:AX, then P."""
    out = list(lines)
    for i in range(len(out) - 6):
        q = _m._parse_all(out[i:i + 7])
        if not q or [x[0] for x in q] not in (["les", "mov", "mov", "add", "adc", "mov", "mov"],
                                                               ["les", "mov", "mov", "sub", "sbb", "mov", "mov"]) or q[0][1][0] != "di":
            continue
        low, high = q[1][1][1], q[2][1][1]
        if q[1][1][0] == "dx" and q[2][1][0] == "ax" and _m.is_mem(low) and _m.is_mem(high) and "[di" not in low + high \
                and q[3][1][0] == "dx" and q[4][1][0] == "ax" and "es:[di" in q[3][1][1] and "es:[di" in q[4][1][1] \
                and q[5][1][1] == "dx" and q[6][1][1] == "ax" and _m.dead(out, i + 7, {"ax", "dx"}):
            out[i:i + 7] = [f"\tmov\tax,{low}", f"\tmov\tdx,{high}", out[i], f"\t{q[3][0]}\tax,{q[3][1][1]}",
                            f"\t{q[4][0]}\tdx,{q[4][1][1]}", f"\tmov\t{q[5][1][0]},ax", f"\tmov\t{q[6][1][0]},dx"]
    swap = {"ax": "dx", "dx": "ax"}
    for i in range(len(out) - 5):  # `G := P^.F + G`: only the names differ
        q = _m._parse_all(out[i:i + 6])
        if q and [x[0] for x in q] == ["mov", "mov", "add", "adc", "mov", "mov"] \
                and [q[0][1][0], q[1][1][0], q[2][1][0], q[3][1][0], q[4][1][1], q[5][1][1]] == ["dx", "ax", "dx", "ax", "dx", "ax"] \
                and all("es:[di" in x[1][1] for x in q[:2]) and all(_m.is_mem(x[1][1]) for x in q[2:4]) and _m.dead(out, i + 6, {"ax", "dx"}):
            out[i:i + 6] = [re.sub(r"\b(ax|dx)\b", lambda g: swap[g[1]], x) for x in out[i:i + 6]]
    return out


def compare_through_ax(lines: list[str]) -> list[str]:
    """A word behind a pointer compared with a value already in DX or CX: Delphi loads it into AX first."""
    out = []
    for i, x in enumerate(lines):
        q = _m.parse(x)
        if q and q[0] == "cmp" and q[1][0].startswith("word ptr es:") and q[1][1] in ("dx", "cx") and _m.dead(lines, i + 1, {"ax"}):
            out += [f"\tmov\tax,{q[1][0]}", f"\tcmp\tax,{q[1][1]}"]
        else:
            out.append(x)
    return out


def subtract_order(lines: list[str]) -> list[str]:
    """Load subtrahend `B` into DX before recomputing shared DI index for `a - b`; also fold `add/sub r, ±2` (non-DI, non-case, flags dead) to `inc/dec` pairs."""
    out = list(lines)
    i = 0
    while i < len(out):
        a = _m.parse(out[i])
        step = {("add", "2"): "inc", ("add", "-2"): "dec", ("sub", "2"): "dec"}.get((a[0], a[1][-1])) if a and a[1] else None
        if step and a and a[1][0] in ("ax", "bx", "cx", "dx", "si"):
            nxt = next((_m.parse(x) for x in out[i + 1:] if _m.parse(x)), None)
            case = nxt and nxt[0] == "cmp" and any("\tjmp\tword ptr cs:" in x for x in out[i + 2:i + 6])
            if not (nxt and nxt[0].startswith("j") and nxt[0] != "jmp") and nxt and nxt[0] not in ("adc", "sbb") and not case:
                out[i:i + 1] = [f"\t{step}\t{a[1][0]}"] * 2
                i += 2
                continue
        if a and a[0] == "mov" and a[1][0] == "al" and _m.is_mem(a[1][1]) and i + 1 < len(out) \
                and _m.parse(out[i + 1]) == ("push", ["ax"]):
            # a byte stored through a recomputed index: Delphi holds it in DL, Borland spills AX
            j = next((k for k in range(i + 2, len(out)) if _m.parse(out[k]) == ("pop", ["ax"])), None)
            s = _m.parse(out[j + 1]) if j is not None and j + 1 < len(out) else None
            mid = out[i + 2:j] if j is not None else []
            if j is not None and s and s[0] == "mov" and s[1][1] == "al" and _m.is_mem(s[1][0]) and mid \
                    and all((px := _m.parse(x)) and "dx" not in _m.regs_in(x) and "dl" not in x
                            and px[0] not in ("call", "push", "pop") for x in mid) \
                    and _m.dead(out, j + 2, {"ax", "dx"}):
                out[i:j + 2] = [f"\tmov\tdl,{a[1][1]}"] + mid + [f"\tmov\t{s[1][0]},dl"]
                i += 1
                continue
        if a and a[0] == "mov" and a[1][0] == "ax" and _m.is_mem(a[1][1]) and _m.parse(out[i + 1]) == ("push", ["ax"]) \
                if i + 1 < len(out) else False:
            j = next((k for k in range(i + 2, len(out)) if _m.parse(out[k]) == ("pop", ["ax"])), None)
            if j is not None and j + 1 < len(out):
                s = _m.parse(out[j + 1])
                mid = out[i + 2:j]
                if a and s and s[0] == "sub" and s[1][0] == "ax" and _m.is_mem(s[1][1]) and mid and i >= len(mid) \
                        and out[i - len(mid):i] == mid and all((px := _m.parse(x)) and "dx" not in _m.regs_in(x) and
                                                             px[0] not in ("call", "push", "pop") for x in mid) \
                        and _m.dead(out, j + 2, {"dx"}):
                    out[i:j + 2] = [f"\tmov\tdx,{s[1][1]}"] + mid + [f"\tmov\tax,{a[1][1]}", "\tsub\tax,dx"]
                    i = j + 2
                    continue
        i += 1
    return out


def odd_test(lines: list[str]) -> list[str]:
    """rtl.h's ODD: `test word ptr m,1; jne` -> Delphi's Odd, `mov al,byte ptr m; shr al,1; jb`."""
    out: list[str] = []
    converted = False
    for idx, (x, y) in enumerate(zip(lines, [*lines[1:], ""])):
        q, after = _m.parse(x), _m.parse(y)
        if q and after and q[0] == "test" and q[1][1] == "1" and q[1][0].startswith("word ptr ") \
                and after[0] in ("jne", "je", "jnz", "jz") and _m.dead(lines, idx + 2, {"al"}):
            out += [f"\tmov\tal,byte{q[1][0][4:]}", "\tshr\tal,1"]
            converted = True
        elif converted and q and q[0] in ("jne", "je", "jnz", "jz"):
            out.append(re.sub(r"\tj\w+\t", "\tjb\t" if q[0] in ("jne", "jnz") else "\tjae\t", x))
            converted = False
        else:
            converted = False
            out.append(x)
    return out


def parameter_compared_first(lines: list[str]) -> list[str]:
    """`Param = Obj.Field` of two pointers: Borland loads the field and compares the parameter; Delphi loads the
    parameter, on the left, first. Only where the object is itself a parameter: Borland writes `Obj.Field = Param` alike."""
    out = list(lines)
    for i in range(len(out) - 5):
        q = _m._parse_all(out[i:i + 6])
        if not q or [x[0] for x in q] != ["les", "mov", "mov", "cmp", "jne", "cmp"]:
            continue
        field_high, field_low, high, low = q[1][1], q[2][1], q[3][1], q[5][1]
        a, b, c, d = (_m.split_disp(x[1]) for x in (field_high, field_low, high, low))
        if q[0][1][1].startswith("dword ptr [bp+") and [field_high[0], field_low[0], high[0], low[0]] == ["ax", "dx", "ax", "dx"] and a and b and c and d \
                and "es:" in field_low[1] and low[1].startswith("word ptr [bp+") and a == (b[0], b[1] + 2) \
                and c == (d[0], d[1] + 2) and _m.dead(out, i + 6, {"ax", "dx"}):
            out[i:i + 6] = [f"\tmov\tax,{low[1]}", f"\tmov\tdx,{high[1]}", out[i], f"\tcmp\tdx,{field_high[1]}", out[i + 4],
                            f"\tcmp\tax,{field_low[1]}"]
    return out


def held_quotient(lines: list[str]) -> list[str]:
    """For `(X + T[i].F)*S div K - X*S div K` (enclosing-frame S via DI), hold second quotient in BX instead of SI and reload frame pointer for S."""
    out = list(lines)
    first = ["mov", "imul", "les", "add", "mov", "mov", "add", "mul", "cwd", "mov", "idiv", "sub", "mov", "mov"]
    for i in range(1, len(out) - len(first) + 1):
        q = _m._parse_all(out[i:i + len(first)])
        if not q or [x[0] for x in q] != first or q[0][1] != ["si", "ax"] or q[11][1] != ["ax", "si"] or q[2][1][0] != "si" \
                or q[3][1] != ["si", "ax"] or q[6][1] != ["ax", "dx"] or not q[7][1][0].startswith("word ptr ss:[di") or q[13][1][0] != "di":
            continue
        w = out[i:i + len(first)]
        out[i:i + len(first)] = [
            "\tmov\tbx,ax", w[1], f"\tles\tdi,{q[2][1][1]}", "\tadd\tdi,ax", f"\tmov\tax,{q[4][1][1].replace('[si', '[di')}",
            f"\tadd\tax,{q[5][1][1]}", w[13], *w[7:11], "\tsub\tax,bx", w[12]]
    if out != lines and not any("si" in _m.regs_in(x) for x in out if _m.parse(x) and _m.parse(x) not in (("push", ["si"]), ("pop", ["si"]))):
        out = [x for x in out if _m.parse(x) not in (("push", ["si"]), ("pop", ["si"]))]
    return out


def _displacement(n: int) -> str:
    return f"{n:+d}" if n else ""


def zero_word_store(body: list[str]) -> list[str]:
    """`X := 0` on a Word local or global: Delphi zeroes AX and stores it (`xor ax, ax; mov X, ax`) where Borland
    stores the immediate. Not a half of a LongInt constant (Delphi stores both halves as immediates), and only
    where AX is dead after the store."""
    def zero(line: str) -> bool:
        q = _m.parse(line)
        return q is not None and q[0] == "mov" and len(q[1]) == 2 and re.match(r"word ptr (?:\[bp-|DGROUP:)", q[1][0]) is not None and q[1][1] == "0"
    out: list[str] = []
    after_pair = False
    for k, line in enumerate(body):
        q = _m.parse(line)
        def place(op: str) -> tuple[str, int] | None:  # (variable, byte offset) of a word store target
            m = re.fullmatch(r"word ptr (?:\[(\w+)([+-]\d+)?\]|(DGROUP:\w+)([+-]\d+)?|(DGROUP:\w+\[\w+)([+-]\d+)?\])", op)
            return (m[1] or m[3] or m[5], int(m[2] or m[4] or m[6] or 0)) if m else None
        def half(j: int, _q=q, _k=k) -> bool:  # the other half of a LongInt constant stored to the same variable
            if not 0 <= j < len(body) or not (r := _m.parse(body[j])) or r[0] != "mov" or len(r[1]) != 2 \
                    or not re.fullmatch(r"-?\d+", r[1][1]) or not _q or len(_q[1]) != 2:
                return False
            here, there = place(_q[1][0]), place(r[1][0])
            if here and there and there[1] == here[1] + 2 and 0 < int(r[1][1]) < 0x8000:
                return False  # a whole number of 65536ths is rarer than two Word fields
            return bool(here and there) and here[0] == there[0] and there[1] - here[1] == 2 * (_k - j)  # Borland stores the high half first
        element = q and q[0] == "mov" and re.fullmatch(r"word ptr DGROUP:(\w+\[(?:bx|di))([+-]\d+)?\]", q[1][0])
        r = _m.parse(body[k + 1]) if k + 1 < len(body) else None
        if element and zero(line) and r and r[0] == "mov" and r[1][1:] == ["0"] and _m.dead(body, k + 2, {"ax"}) \
                and r[1][0] == f"word ptr DGROUP:{element.group(1)}{_displacement(int(element.group(2) or 0) - 2)}]":
            continue  # the pair is written with its low half
        r = _m.parse(body[k - 1]) if k else None
        if element and zero(line) and r and r[0] == "mov" and r[1][1:] == ["0"] and _m.dead(body, k + 1, {"ax"}) \
                and r[1][0] == f"word ptr DGROUP:{element.group(1)}{_displacement(int(element.group(2) or 0) + 2)}]":
            out += ["\txor\tax,ax", f"\tmov\t{q[1][0]},ax", f"\tmov\t{r[1][0]},ax"]  # a LongInt array element
            continue
        ends_pair = half(k - 1) and not after_pair
        starts_pair = not ends_pair and half(k + 1)
        pair = ends_pair or starts_pair
        after_pair = ends_pair  # this line ends one
        if q and zero(line) and not pair and _m.dead(body, k + 1, {"ax"}):
            out += ["\txor\tax,ax", f"\tmov\t{q[1][0]},ax"]
        else:
            out.append(line)
    return out


def field_add(body: list[str]) -> list[str]:
    """`F := F + K` on a word field through ES: Borland adds in memory (`add word ptr es:[di+n],K`), Delphi
    loads, adds and stores through AX. Only where AX is dead after the add."""
    out = list(body)
    i = 0
    while i < len(out):
        q = _m.parse(out[i])
        if q and q[0] in ("add", "sub") and len(q[1]) == 2 and q[1][0].startswith("word ptr es:") \
                and re.fullmatch(r"-?\d+", q[1][1]) and _m.dead(out, i + 1, {"ax"}) \
                and (_m.parse(out[i + 1]) or ("",))[0] not in ("adc", "sbb"):  # Inc on a LongInt adds in memory
            field, k = q[1]
            out[i:i + 1] = [f"\tmov\tax,{field}", f"\t{q[0]}\tax,{k}", f"\tmov\t{field},ax"]
            i += 3
            continue
        i += 1
    return out
