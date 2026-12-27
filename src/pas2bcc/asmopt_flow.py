"""Control-flow, loop, branch-uncrossing, switch-table, and part-inlining rules for `asmopt`."""

from __future__ import annotations

import itertools
import re

import pas2bcc.asmopt as _m


def jump_to_next(lines: list[str]) -> list[str]:
    """`jmp L` right before `L:`: left by `#pragma option -O-` (no jump optimization); Delphi emits none.
    An empty arm of a jump-table `case` is a second `jmp` after a `jmp`, which the table still names (see main): such a
    procedure is left alone."""
    if any(re.search(r"\bjmp\tword ptr cs:", x) for x in lines) and any(
            (a := _m.parse(x)) and (b := _m.parse(y)) and a[0] == b[0] == "jmp" for x, y in zip(lines, lines[1:])):
        return lines
    lines = [x for k, x in enumerate(lines)  # a second `jmp` after a `jmp` is unreachable
             if not ((q := _m.parse(x)) and q[0] == "jmp" and not _m.is_mem(q[1][0]) and q[1][0] not in _m.WORD_REGS
                     and k and (b := _m.parse(lines[k - 1])) and b[0] == "jmp")]
    lines = [x for k, x in enumerate(lines)
             if not ((q := _m.parse(x)) and q[0] == "jmp" and not _m.is_mem(q[1][0]) and q[1][0] not in _m.WORD_REGS
                     and k + 1 < len(lines) and (m := _m.LABEL.match(lines[k + 1])) and q[1][0].split()[-1] == m.group(1))]
    out: list[str] = []
    for k, x in enumerate(lines):  # `jcc A; jmp B; A:` -> `j!cc B`: wasm expands it again when B is out of range
        a, b = _m.parse(x), _m.parse(lines[k - 1]) if k else None
        m = _m.LABEL.match(lines[k + 1]) if k + 1 < len(lines) else None
        if a and a[0] == "jmp" and not _m.is_mem(a[1][0]) and a[1][0] not in _m.WORD_REGS \
                and b and b[0] in _m.INVERSE and m and b[1][0].split()[-1] == m.group(1) \
                and not m.group(1).startswith("OVER"):  # see arm_ends
            out[-1] = f"\t{_m.INVERSE[b[0]]}\t{a[1][0].split()[-1]}"
        else:
            out.append(x)
    return out


def unshort_jumps(lines: list[str]) -> list[str]:
    """Drop `short` from a conditional jump whose target the rewritten code may have moved out of short range: wasm then
    picks the form. In a long procedure every one goes: wasm's early passes see other distances."""
    at, offsets = 0, []
    for x in lines:
        offsets.append(at)
        at += approximate_size(x)
    labels = {m.group(1): offsets[k] for k, x in enumerate(lines) if (m := _m.LABEL.match(x))}
    out = []
    for k, x in enumerate(lines):
        q = _m.parse(x)
        if q and q[0] in _m.INVERSE and q[1][0].startswith("short ") and at > _m.LONG_PROCEDURE:
            x = x.replace("short ", "")
        elif q and q[0] in _m.INVERSE and q[1][0].startswith("short ") \
                and abs(labels.get(q[1][0].split()[-1], offsets[k]) - offsets[k]) > SHORT_REACH:
            x = x.replace("short ", "")
        out.append(x)
    return out


def assembler_forms(lines: list[str], frame: int | None) -> list[str]:
    """`push -n` -> the unsigned 16-bit hex wasm accepts (and Delphi encodes); `enter` raised to FRAME,
    or `push bp; mov bp, sp` replaced by `enter FRAME, 0` when Borland built no frame."""
    out: list[str] = []
    for line in lines:
        q = _m.parse(line)
        if frame is not None and q == ("mov", ["bp", "sp"]) and out and _m.parse(out[-1]) == ("push", ["bp"]):
            out[-1] = f"\tenter\t{frame},0"
            continue
        if frame is not None and q == ("pop", ["bp"]) and any((px := _m.parse(x)) and px[0] == "enter" for x in out):
            line = "\tleave"  # the new frame moved SP below BP
        if q and q[0] == "push" and re.fullmatch(r"-\d+", q[1][0]):
            line = f"\tpush\t0{int(q[1][0]) & 0xFFFF:X}h"
        elif q and q[0] == "enter" and frame is not None:
            size = int(q[1][0])
            line = f"\tenter\t{max(frame, size)},{q[1][1]}"
        out.append(line)
    return out


UNCROSS_LIMIT = 40


def collapse_branches(lines: list[str]) -> list[str]:
    """`jcc @@n; jmp L; @@n:` -> `j!cc L`, and `jmp short L` -> `jmp L`.

    Borland expands branches it laid out of range; the Delphi-shaped code
    is laid out differently, so wasm sizes every jump again and expands an
    out-of-range conditional the same way (`j!cc $+5; jmp near L`).
    """
    out: list[str] = []
    i = 0
    while i < len(lines):
        a = _m.parse(lines[i])
        b = _m.parse(lines[i + 1]) if i + 1 < len(lines) else None
        m = _m.LABEL.match(lines[i + 2]) if i + 2 < len(lines) else None
        if a and a[0] in _m.INVERSE and b and b[0] == "jmp" and m and a[1][0].split()[-1] == m.group(1) \
                and m.group(1).startswith("@@"):
            out.append(f"\t{_m.INVERSE[a[0]]}\t{b[1][0].split()[-1]}")
            i += 3
            continue
        if a and a[0] == "jmp" and a[1][0].startswith("short "):
            out.append(f"\tjmp\t{a[1][0].split()[-1]}")
        else:
            out.append(lines[i])
        i += 1
    return out


def _shared_store(out: list[str], i: int, k: int) -> int | None:
    """The end of the store at label line k that Borland shares with the arm jumping there from line i, although the arm
    has only loaded AL or half the address in ES:BX; Delphi joins its arms between statements, never inside one."""
    before, first = _m.parse(out[i - 1]) if i else None, _m.parse(out[k + 1])
    if not before or not first:
        return None
    if before[0] == "mov" and before[1][0] == "al" and _m.is_mem(before[1][1]) and first[0] == "mov" and first[1][1] == "al" \
            and first[1][0].startswith("byte ptr [bp-"):
        return k + 2
    if before[0] == "les" and first == ("add", ["bx", "ax"]):
        for j in range(k + 2, min(k + 2 + UNCROSS_LIMIT, len(out))):
            r = _m.parse(out[j])
            if not r or r[0].startswith("j") or r[0] == "call":
                return None
            if r[0] == "mov" and "es:[bx" in r[1][0]:
                return j + 1
    if before[0] == "add" and before[1][0] in ("bx", "di") and first[0] == "mov" and first[1][0] in ("al", "ax") \
            and f"es:[{before[1][0]}" in first[1][1]:
        then = _m.parse(out[k + 2])
        if then and then[0] == "mov" and then[1][1] == first[1][0] and _m.is_mem(then[1][0]) and not _m.regs_in(then[1][0]) - {"bp"}:
            return k + 3  # the value at the address just formed
    return None


def _own_calls(copy: list[str]) -> list[int]:
    """The calls in copy, less each string function whose result is the next argument of a later one."""
    q = [_m._must_parse(x) for x in copy]
    return [n for n, r in enumerate(q) if r[0] == "call" and not (
        r[1][0].split()[-1] in _m.STRING_CALLEES and n + 2 < len(q) and q[n + 1][0] == "lea" and q[n + 2] == ("push", ["ax"]))]


def uncross(lines: list[str]) -> list[str]:
    """Duplicate Borland's cross-jumped tail merges back into jumping arms (iteratively up to next label).

    Skips real joins (`jmp`/`ret` first), conditional jumps, and tails > `UNCROSS_LIMIT`. Multi-call tails to
    epilogue split after the first post-call frame store so each arm keeps its own `x := F(...)`.
    """
    out = list(lines)
    for i, line in enumerate(out):
        q = _m.parse(line)
        if not (q and q[0] == "jmp" and not q[1][0].startswith(("word ptr", "dword ptr", "far ptr"))):
            continue
        k = _m.label_index(out, q[1][0].split()[-1])
        if k is None or k < i:
            continue
        prev = next((_m.parse(x) for x in reversed(out[:k]) if _m.parse(x)), None)
        skip, after = _m.parse(out[i - 1]) if i else None, _m.LABEL.match(out[i + 1]) if i + 1 < len(out) else None
        if skip == ("mov", ["ax", "1"]) and after and k == i + 3 and _m.parse(out[i + 2]) == ("xor", ["ax", "ax"]):
            continue  # a comparison's `1 or 0`
        if skip == ("mov", ["al", "0"]) and after and k == i + 3 and _m.parse(out[i + 2]) == ("mov", ["al", "1"]):
            continue  # `? 0 : 1`
        whole_arm = skip and skip[0] in _m.INVERSE and after and skip[1][0].split()[-1] == after.group(1)  # merged entirely
        if whole_arm and i > 2 and _m.parse(out[i - 3]) in (("mov", ["ah", "0"]), ("cbw", [])):
            whole_arm = None  # a one-label `switch` leaves for the statement after it
        if prev is None or prev[0] in ("jmp", "ret", "retf") or q[1][0].split()[-1] in _m.STATEMENT_LABELS and not whole_arm:
            continue
        if end := _shared_store(out, i, k):
            label = f"@uncross@{next(_m.UNCROSS_LABELS)}"
            _m.STATEMENT_LABELS.add(label)
            following = next((r for x in out[i + 1:] if (r := _m.parse(x))), None)
            joins = {ml.group(1) for x in itertools.takewhile(_m.LABEL.match, out[end:]) if (ml := _m.LABEL.match(x))}
            same = following and following[0] == "jmp" and (following == _m.parse(out[end]) or following[1][0].split()[-1] in joins)
            leave = [] if same else [f"\tjmp\t{label}"]  # the arm runs into its own jump there
            return uncross(_drop_label(out[:i] + out[k + 1:end] + leave + out[i + 1:end] + [f"{label}:"] + out[end:],
                                       q[1][0].split()[-1]))
        copy, j = [], k + 1
        while j < len(out):
            m = _m.LABEL.match(out[j])
            if m:
                copy.append(f"\tjmp\t{m.group(1)}")
                break
            r = _m.parse(out[j])
            if r:
                if r[0].startswith("j") and r[0] != "jmp":
                    # the next statement's test: the arm's statement ended at its first call
                    first = min(_own_calls(copy), default=None)
                    if _m.ARM_CALLS and first is not None and first < UNCROSS_LIMIT:
                        at = [n for n in range(k + 1, j) if _m.parse(out[n])][first] + 1
                        label = f"@uncross@{next(_m.UNCROSS_LABELS)}"
                        _m.STATEMENT_LABELS.add(label)
                        return uncross(_drop_label(out[:i] + copy[:first + 1] + [f"\tjmp\t{label}"] + out[i + 1:at]
                                                   + [f"{label}:"] + out[at:], q[1][0].split()[-1]))
                    copy = []
                    break
                copy.append(out[j])
                if r[0] in ("jmp", "ret", "retf"):
                    break
            j += 1
        if _m.ARM_CALLS and copy and _m._must_parse(copy[-1])[0] == "jmp" and not _m.LABEL.match(out[j]) \
                and (first := min(_own_calls(copy), default=None)) is not None and first < UNCROSS_LIMIT:
            # a loop's next statements up to its jump back: the arm ends with its own call
            at = [n for n in range(k + 1, j) if _m.parse(out[n])][first] + 1
            label = f"@uncross@{next(_m.UNCROSS_LABELS)}"
            _m.STATEMENT_LABELS.add(label)
            return uncross(_drop_label(out[:i] + copy[:first + 1] + [f"\tjmp\t{label}"] + out[i + 1:at] + [f"{label}:"] + out[at:],
                                       q[1][0].split()[-1]))
        if copy and _m._must_parse(copy[-1])[0] in ("ret", "retf") and sum(_m._must_parse(x)[0] == "call" for x in copy) == 1:
            # a merged call reaching the epilogue: Delphi's arm ends `jmp` to the shared epilogue
            # (one call only: a longer shared tail is a source-level join Delphi keeps too)
            end = j  # first epilogue instruction in out
            for x in reversed(out[k + 1:j]):
                r = _m.parse(x)
                if r and not (r[0] in ("leave", "pop", "mov") and r[1] in ([], ["bp"], ["sp", "bp"])):
                    break
                end -= 1
            body = [x for x in out[k + 1:end] if _m.parse(x)]
            label = f"@uncross@{next(_m.UNCROSS_LABELS)}"
            if len(body) <= UNCROSS_LIMIT:
                return uncross(_drop_label(out[:i] + body + [f"\tjmp\t{label}"] + out[i + 1:end] + [f"{label}:"] + out[end:],
                                           q[1][0].split()[-1]))
        calls = [n for n, x in enumerate(copy) if _m._must_parse(x)[0] == "call"]
        if copy and (_m._must_parse(copy[-1])[0] in ("ret", "retf") or j < len(out) and _m.LABEL.match(out[j]) and len(calls) > 1):
            # a longer merged tail: the arm's own statement ends at its first frame store after a call
            # (`x := F(...)`), or under `/* ARM CALLS */` at that first call; copy up to there and jump past
            # the fall-through copy
            # before a label the statements after the arm's call show as a store ahead of the next call
            stores = len(calls) > 1 and any((r := _m._must_parse(x))[0] == "mov" and _m.is_mem(r[1][0]) for x in copy[calls[0]:calls[1]])
            store = next((n for n in range(calls[0] + 1, len(copy)) if calls and _m._must_parse(copy[n])[0] == "mov"
                          and re.fullmatch(r"(byte|word) ptr \[bp-\d+\]", _m._must_parse(copy[n])[1][0])),
                         calls[0] if _m.ARM_CALLS and (_m._must_parse(copy[-1])[0] != "jmp" or stores) else None) if calls else None
            if store is not None and _m._must_parse(copy[store])[1][1:] == ["dx"] and _m._must_parse(copy[store + 1])[0] == "mov" \
                    and _m._must_parse(copy[store + 1])[1][1:] == ["ax"]:
                store += 1  # both halves of a LongInt
            if store is not None and store < UNCROSS_LIMIT:
                at = [n for n in range(k + 1, j) if _m.parse(out[n])][store] + 1
                label = f"@uncross@{next(_m.UNCROSS_LABELS)}"
                _m.STATEMENT_LABELS.add(label)  # the next statement: a join Delphi keeps
                return uncross(_drop_label(out[:i] + copy[:store + 1] + [f"\tjmp\t{label}"] + out[i + 1:at]
                                           + [f"{label}:"] + out[at:], q[1][0].split()[-1]))
        if not copy or len(copy) > UNCROSS_LIMIT or not _m.LABEL.match(out[j]):
            continue
        return uncross(_drop_label(out[:i] + copy + out[i + 1:], q[1][0].split()[-1]))
    return out


def passes_arm(lines: list[str], start: int, end: int) -> bool:
    """Whether an arm of a `switch` lies between the lines, apart from the arms of a `switch` that itself starts there."""
    nested = {x.split("cs:")[1].split("[")[0] for x in lines[start:end] if "\tjmp\tword ptr cs:" in x}
    arms, table = set(), ""
    for x in lines:
        if m := re.match(r"(\S+)\tlabel\tword", x):
            table = m[1]
        elif x.startswith("\tdw\t") and table not in nested:
            arms.add(x.split("\t")[2])
    return any(x.rstrip(":") in arms for x in lines[start:end])


def unthread(lines: list[str]) -> list[str]:
    """Delphi never threads jumps: inside the then-arm of a forward `jcc L` that ends `jmp E`, an
    earlier `jmp E` came from a nested statement whose own exit is that final `jmp`; point it there."""
    out = list(lines)
    for i, line in enumerate(out):
        q = _m.parse(line)
        if not (q and q[0].startswith("j") and q[0] != "jmp" and q[1]):
            continue
        k = _m.label_index(out, q[1][0].split()[-1])
        if k is None or k < i:
            continue
        m = next((x for x in range(k - 1, i, -1) if _m.parse(out[x])), None)
        last = _m.parse(out[m]) if m is not None else None
        if m is None or not (last and last[0] == "jmp" and not last[1][0].startswith(("word ptr", "far ptr"))):
            continue
        end = last[1][0].split()[-1]
        e = _m.label_index(out, end)
        if e is None or e < k:
            continue
        inner = [x for x in range(i + 1, m) if (r := _m.parse(out[x])) and r[0].startswith("j") and r[1]
                 and r[1][0].split()[-1] == end]
        if not inner or any(re.search(r"\bjmp\s+word ptr|^\s*dw\s", out[x]) for x in range(i + 1, m)):  # switch tables
            continue
        label = f"@unthread@{next(_m.UNCROSS_LABELS)}"
        for x in inner:
            out[x] = f"\t{_m._must_parse(out[x])[0]}\t{label}"
        out = out[:m] + [f"{label}:"] + out[m:]
        if inner[-1] == m - 1 and _m._must_parse(out[m - 1])[0] == "jmp":
            del out[m - 1]  # Borland's duplicate `jmp`, now a jump to the next instruction
        return unthread(out)
    return out


def _drop_label(lines: list[str], name: str) -> list[str]:
    """Delete label `name` once no instruction references it; it would split the arm for later rules."""
    if any(re.search(rf"(?<![\w@]){re.escape(name)}(?![\w@])", x) for x in lines if not _m.LABEL.match(x)):
        return lines
    k = _m.label_index(lines, name)
    return lines if k is None else lines[:k] + lines[k + 1:]


def switch_dispatch(lines: list[str]) -> list[str]:
    """Reshape jump-table `switch` to Delphi `case`: index in AX/AL -> BX (`shl bx, 1`), other addresses via DI, arms jump directly to end (pre-`case` jumps kept)."""
    out = list(lines)
    found = False
    i = 0
    while i < len(out) - 4:
        q = [_m.parse(x) for x in out[i:i + 8]]
        empty_first = len(q) > 6 and q[6] and q[6][0] == "jmp"  # an empty 0 arm
        n = 3 if q[1] and (q[1][0] == "sub" and q[1][1][0] == "bx" or q[1] == ("dec", ["bx"]) and not empty_first) else 2  # selector, [sub], cmp
        qs = _m._parse_all(out[i:i + n + 3])
        if qs and len(qs) == n + 3 and qs[0][0] == "mov" and qs[0][1][0] == "bx" and qs[n - 1][0] == "cmp" \
                and qs[n - 1][1][0] == "bx" and qs[n][0] == "ja" and qs[n + 1] == ("shl", ["bx", "1"]) \
                and qs[n + 2][0] == "jmp" and "cs:" in qs[n + 2][1][0]:
            head = ["\tsub\tax,1" if x == "\tdec\tbx" else x.replace("\tbx,", "\tax,") for x in out[i:i + n]]
            if qs[0][1][1] == "ax":  # the selector is already in AX (a function result)
                head = head[1:]
            widened = _m._parse_all(out[i - 2:i]) if i > 2 else None  # `mov ah,0; sub ax,K`
            if qs[0][1][1] == "ax" and widened and widened[0] in (("mov", ["ah", "0"]), ("xor", ["ah", "ah"]), ("cbw", [])) \
                    and (widened[1][0] == "sub" and widened[1][1][0] == "ax" or widened[1] == ("dec", ["ax"])):
                first = widened[1][1][1] if widened[1][0] == "sub" else "1"
                head = [f"\tsub\tal,{first}", f"\tcmp\tal,{qs[n - 1][1][1]}"]
                out[i - 2:i + n + 2] = head + [out[i + n], "\tcbw\t" if widened[0][0] == "cbw" else "\txor\tah,ah", "\tmov\tbx,ax", out[i + n + 1]]
            elif n == 2 and qs[0][1][1] == "ax" and i and _m.parse(out[i - 1]) in (("mov", ["ah", "0"]), ("xor", ["ah", "ah"])) \
                    and (_m.parse(out[i - 2]) or ("", [""]))[1][0] == "al":  # a byte variable
                out[i - 1:i + n + 2] = [f"\tcmp\tal,{qs[1][1][1]}", out[i + n], "\txor\tah,ah", "\tmov\tbx,ax", out[i + n + 1]]
            elif n == 2 and i and _m.parse(out[i - 1]) == ("cbw", []) and not head[0].startswith("\tmov\tax,"):
                out[i - 1:i + n + 2] = [f"\tcmp\tal,{qs[1][1][1]}", out[i + n], "\tcbw\t", "\tmov\tbx,ax", out[i + n + 1]]
            else:
                out[i:i + n + 2] = head + [out[i + n], "\tmov\tbx,ax", out[i + n + 1]]
            found = True
        i += 1
    if not found:
        return lines
    code = "\n".join(x for x in out if _m.parse(x))
    if not re.search(r"\b(di|bl|bh|xlat)\b", code):
        keep = _m.kept_bx(out)
        for k, line in enumerate(out):
            q = _m.parse(line)
            index = k in keep or q and (q == ("mov", ["bx", "ax"]) and k + 1 < len(out) and _m.parse(out[k + 1]) == ("shl", ["bx", "1"])
                           and "cs:" in out[k + 2] or q == ("shl", ["bx", "1"]) and "cs:" in out[k + 1] or "cs:" in line)
            if q and not index:
                out[k] = re.sub(r"\bbx\b", "di", line)
    dispatch = next(i for i, x in enumerate(out) if "cs:" in x)
    for i, line in enumerate(out):
        q = _m.parse(line)
        if i > dispatch and q and q[0] == "jmp" and not q[1][0].startswith("word ptr"):
            at = _m.label_index(out, q[1][0].split()[-1])
            nxt = _m.parse(out[at + 1]) if at is not None and at + 1 < len(out) else None
            before = next((r for x in reversed(out[:at or 0]) if (r := _m.parse(x))), None)
            falls = before and (before[0] not in ("jmp", "ret", "retf") or before[1] and before[1][0].split()[-1] == q[1][0].split()[-1])
            back = before and before[0] == "jmp" and _m.label_index(out, before[1][0].split()[-1])
            falls = falls or back and back < i  # a loop's exit, behind its jump back
            inner = falls and at is not None and at > i and not passes_arm(out, i, at)
            if nxt and nxt[0] == "jmp" and at is not None and not inner:  # an inner statement's jump to its own arm's end stays
                out[i] = out[at + 1]
    return out


def _table_above(lines: list[str], k: int) -> int:
    """The label line of the jump table that ends right above line k, else the line above k."""
    k -= 1
    while k > 0 and lines[k].startswith("\tdw\t"):
        k -= 1
    return max(k, 0)


def table_first(lines: list[str]) -> list[str]:
    """Move each `switch` jump table from after its procedure to before it, where Delphi puts it. Borland lists a
    procedure's tables last `switch` first, Delphi in the order the `case` statements end: a nested one's table comes
    before the outer one's."""
    out = list(lines)
    i = 0
    while i < len(out):
        m = re.match(r"^(@[@\w]+)\tlabel\tword$", out[i])
        if not m:
            i += 1
            continue
        end = i + 1
        while end < len(out) and out[end].startswith("\tdw\t"):
            end += 1
        table = out[i:end]
        del out[i:end]
        user = next(k for k in range(i - 1, -1, -1) if m.group(1) in out[k])
        start = next(k for k in range(user, -1, -1) if re.search(r"\tproc\b", out[k]))
        test = next((q for x in reversed(out[start:user]) if (q := _m.parse(x)) and q[0] == "ja"), None)
        leaves = _m.label_index(out, test[1][0].split()[-1]) if test else None  # behind the last arm
        behind = max(user, leaves or 0) + 1
        while start and (later := re.match(r"^(@[@\w]+)\tlabel\tword$", out[k := _table_above(out, start)])) \
                and any(later.group(1) in x for x in out[behind:i]):
            start = k  # that table's `switch` starts after this one ends
        out[start:start] = table
        i = end
    return out


def single_exit(lines: list[str]) -> list[str]:
    """`return Result` twice under `#pragma option -O-`: Borland's later one jumps back to the first one's load of the
    result. Delphi's `Exit` jumps to the one load at the end."""
    out = list(lines)
    for i in range(1, len(out) - 1):
        m, load, leave = _m.LABEL.match(out[i - 1]), _m.parse(out[i]), _m.parse(out[i + 1])
        if not (m and load and load[0] == "mov" and load[1][0] in ("ax", "al") and load[1][1].split()[-1].startswith("[bp-")
                and leave and leave[0] == "jmp"):
            continue
        end = _m.label_index(out, leave[1][0].split()[-1])
        k = next((k for k in range(end - 1, i, -1) if _m.parse(out[k])), None) if end is not None and end > i else None
        if k is None or _m._must_parse(out[k])[0] != "jmp" or _m._must_parse(out[k])[1][0].split()[-1] != m.group(1):
            continue
        last = f"@exit@{next(_m.UNCROSS_LABELS)}"
        out[k:k + 1] = [f"{last}:", out[i]]
        out[i:i + 2] = [f"\tjmp\t{last}"]
        return [re.sub(rf"{re.escape(m.group(1))}(?![\w@:])", last, x) for x in out]
    return out


SHORT_REACH = 128  # a short jump's backward reach in bytes, from the end of the jump


SHORT_JCC = 2


def approximate_size(line: str) -> int:
    """Upper estimate of an instruction's encoded size in bytes (labels 0), for choosing short or long jumps."""
    if _m.LABEL.match(line) or not (q := _m.parse(line)):
        return 0
    if q[0] == "db":
        return len(q[1])
    if q[0] == "call":
        return 5 if "far" in q[1][0] else 3
    text = " ".join(q[1])
    size = 1 + ("[" in text) + ("es:" in text)
    if "DGROUP:" in text or re.search(r"\[bp[+-]\d+\]", text):
        size += 2
    if re.search(r"(?:^|,)\s*-?\d+$", text):
        size += 2
    return size + (q[0] not in ("push", "pop", "inc", "dec", "ret", "retf", "leave"))


def long_loops(body: list[str]) -> list[str]:
    """Reshape LongInt `for I := K to/downto E` (K const/Word, E const) to test K in DX:AX before storing and enter past the top step."""
    out = list(body)
    word = r"word ptr \[bp([+-]\d+)\]"
    for i in range(len(out) - 12):
        store = [re.fullmatch(rf"\tmov\t{word},(\w+)", x) for x in out[i:i + 2]]
        if not _m._all_some(store) or int(store[0][1]) != int(store[1][1]) + 2:
            continue
        start = (store[0][2], store[1][2])
        if start == ("0", "ax") and out[i - 1] == "\tmov\tah,0":
            first = ["\txor\tdx,dx"]
        elif start[0] == "0" and start[1].isdigit():
            first = [f"\tmov\tax,{start[1]}", "\txor\tdx,dx"]
        elif start == ("dx", "ax"):
            first = []
        else:
            continue
        high, low = (f"word ptr [bp{m[1]}]" for m in store)
        loads = [f"\tmov\tax,{high}", f"\tmov\tdx,{low}"]
        loaded = out[i + 2:i + 4] == loads
        k = i + 4 if loaded else i + 2
        test = _m.parse(out[k])
        if not test or test[0] != "cmp" or test[1][0] != ("ax" if loaded else high):
            continue
        last_high = test[1][1]
        k += 1
        names: list[str] = []  # the labels and jump targets from here to the loop's top
        shape, last_low = [], ""
        while k < len(out):
            ml = _m.LABEL.match(out[k])
            ql = _m.parse(out[k]) if not ml else None
            if ml:
                shape.append(":")
                names.append(ml[1])
            elif ql and (ql[0].startswith("j") or ql[0] == "cmp" and not last_low and ql[1][0] == ("dx" if loaded else low)):
                shape.append(ql[0])
                names.append(ql[1][0].split()[-1])
                if ql[0] == "cmp":
                    last_low = ql[1][1]
            else:
                break
            k += 1
        tests = [x for x in shape if x not in (":", "jmp")]
        m = re.fullmatch(word, last_high)
        if len(tests) != 4 or tests[1] != "jne" or tests[2] != "cmp" or shape[-1] != ":" \
                or (last_low != f"word ptr [bp{int(m[1]) - 2:+d}]" if m else not (last_high.isdigit() and last_low.isdigit())):
            continue
        top = names[-1]
        steps = {"add": [f"\tadd\t{low},1", f"\tadc\t{high},0"], "sub": [f"\tsub\t{low},1", f"\tsbb\t{high},0"]}
        end, way = next(((e, way) for e in range(k, len(out) - 3) for way, step in steps.items() if out[e:e + 2] == step
                         and (q := _m.parse(out[e + 2])) and q[0] == "jmp" and q[1][0].split()[-1] == top), (0, ""))
        if not end or not (leave := _m.LABEL.match(out[end + 3])) or not (again := _m.LABEL.match(out[end - 1])):
            continue
        tail = [f"\tcmp\t{'ax' if loaded else high},{last_high}", f"\tjne\tshort {again[1]}", f"\tcmp\t{'dx' if loaded else low},{last_low}"]
        tail = [*loads, *tail] if loaded else tail
        at = next((end - 1 - len(x) for x in ([*tail, f"\tje\tshort {leave[1]}"], [*tail, f"\tjne\tshort {again[1]}", f"\tjmp\tshort {leave[1]}"])
                   if out[end - 1 - len(x):end - 1] == x), None)
        if at is None:
            continue
        body_label, next_label = f"{top}t", f"{top}n"
        _m.STATEMENT_LABELS.update({body_label, next_label})
        past, before, beyond = ("jg", "jl", "ja") if way == "add" else ("jl", "jg", "jb")
        final = [f"\tmov\tax,{low}", f"\tmov\tdx,{high}"] if loaded else []
        out[i:end + 3] = [*first, f"\tcmp\tdx,{last_high}", f"\t{past}\t{leave[1]}", f"\t{before}\t{top}@for", f"\tcmp\tax,{last_low}",
                          f"\t{beyond}\t{leave[1]}", f"{top}@for:", f"\tmov\t{low},ax", f"\tmov\t{high},dx", f"\tjmp\t{body_label}",
                          f"{next_label}:", *steps[way], f"{body_label}:", *out[k:at], *final, f"\tcmp\t{'dx' if loaded else high},{last_high}",
                          f"\tjne\t{next_label}", f"\tcmp\t{'ax' if loaded else low},{last_low}", f"\tjne\t{next_label}"]
        return long_loops(out)
    return out


def rotate_loops(body: list[str]) -> list[str]:
    """Rotate `for (;;) { S; if (I == E) break; I++; }` (incl. `-O-` `jne K; jmp O; K:`) to `jmp T; N: inc I; T: S; cmp I,E; jne N; O:` when T has no other jump and step writes I."""
    out = list(body)
    i = 1
    while i < len(out) - 3:
        skip, leave, kept = _m.parse(out[i - 1]), _m.parse(out[i]), _m.LABEL.match(out[i + 1])
        if skip and skip[0] == "jne" and leave and leave[0] == "jmp" and kept and skip[1][0].split()[-1] == kept.group(1):
            end = next((k for k in range(i + 2, min(i + 5, len(out) - 1)) if (q := _m.parse(out[k])) and q[0] == "jmp"), None)
            o = leave[1][0].split()[-1]
            if end and (m := _m.LABEL.match(out[end + 1])) and m.group(1) == o \
                    and sum(bool(re.search(rf"{re.escape(kept.group(1))}(?![\w@])", x)) for x in out) == 2:
                out[i - 1:i + 2] = [f"\tje\tshort {o}"]
        i += 1
    def index_refs(seq: list[str]) -> dict[str, list[int]]:
        by_label: dict[str, list[int]] = {}
        for k, x in enumerate(seq):
            q = _m.parsed(x)
            if q and q[1]:
                by_label.setdefault(q[1][0].split()[-1], []).append(k)
        return by_label

    refs_by_label = index_refs(out)
    i = 0
    while i < len(out):
        top = _m.LABEL.match(out[i])
        if not top:
            i += 1
            continue
        t = top.group(1)
        refs = refs_by_label.get(t, [])
        entry = bool(i > 2 and refs[:1] == [i - 2] and (q := _m.parsed(out[i - 1])) and q[0] == "jmp")  # `jle T; jmp O; T:`
        refs = refs[entry:]
        # refs before the last: a `repeat` that starts the body
        if not refs or refs[0] < i or out[refs[-1]].split()[0] != "jmp" or refs[-1] + 1 >= len(out) \
                or not (mo := _m.LABEL.match(out[refs[-1] + 1])):
            i += 1
            continue
        j, o = refs[-1], mo.group(1)
        c = next((k for k in range(j - 1, i, -1) if (q := _m.parsed(out[k])) and q[0] == "je"
                  and q[1][0].split()[-1] == o), None)
        step = out[c + 1:j] if c else []
        cmp = _m.parsed(out[c - 1]) if c else None
        load = _m.parsed(out[c - 2]) if c and c - 2 > i else None
        # the counter: cmp's first operand, or the variable `mov ax, I` loaded for `cmp ax, Limit`
        counter = load[1][1] if cmp and load and load[0] == "mov" and load[1][0] == cmp[1][0] else cmp and cmp[1][0]
        if not (c is not None and cmp and cmp[0] == "cmp" and 1 <= len(step) <= 2 and not any(_m.LABEL.match(x) for x in step)
                and all((q := _m.parsed(x)) and q[0] in ("inc", "add", "dec", "sub") and q[1][0] == counter for x in step)
                and not any(_m.LABEL.match(x) for x in out[c - 1:j])):
            i += 1
            continue
        n = f"{t}r"
        _m.STATEMENT_LABELS.update({t, n})
        back = step + out[i + 1:c]
        if sum(map(approximate_size, back)) + SHORT_JCC < SHORT_REACH:
            bottom = [f"\tjne\tshort {n}"]
        else:  # out of short range: Borland's `je @@k; jmp N; @@k:`
            bottom = [f"\tje\t{n}x", f"\tjmp\t{n}", f"{n}x:"]
        if entry:
            out[i - 2] = out[i - 2].replace(t, f"{t}e")
        out = out[:i] + [f"{t}e:"] * entry + [f"\tjmp\tshort {t}", f"{n}:"] + step + [f"{t}:"] + out[i + 1:c] + bottom + out[j + 1:]
        refs_by_label = index_refs(out)
        i += 1  # an inner loop may start inside this one
    return out


def case_register(body: list[str]) -> list[str]:
    """Load byte frame `case` selector once (`mov al, V; cmp al, ...`) instead of repeated memory compares when AX dead and each branch label is targeted only by the prior `jne` after an arm's `jmp` (globals/words/if-chains stay in memory)."""
    out = list(body)
    i = 0
    while i < len(out):
        q = _m.parse(out[i])
        if not (q and q[0] == "cmp" and len(q[1]) == 2 and re.fullmatch(r"byte ptr \[bp.+", q[1][0])
                and re.fullmatch(r"-?\d+", q[1][1]) and i + 1 < len(out)
                and (j := _m.parse(out[i + 1])) and j[0] in ("je", "jne")):
            i += 1
            continue
        operand = q[1][0]
        chain, k = [i], i
        while True:
            jump = _m.parse(out[k + 1])
            if jump is None:
                break
            nxt = None
            around = _m.parse(out[k + 2]) if k + 4 < len(out) else None  # out of range: `je L; jmp T; L:`
            far_jump = jump[0] == "je" and around is not None and around[0] == "jmp" and (lm := _m.LABEL.match(out[k + 3])) \
                and lm.group(1) == jump[1][0].split()[-1] \
                and not _m.LABEL.match(out[k + 4])  # an `||` shares its arm: `L: T0:`
            if jump[0] == "jne" or far_jump:
                jmp_inst = around if far_jump and around is not None else jump
                target = jmp_inst[1][0].split()[-1]
                at = next((m for m, x in enumerate(out) if (lm := _m.LABEL.match(x)) and lm.group(1) == target), None)
                refs = sum(1 for x in out if (r := _m.parse(x)) and r[1] and r[1][0].split()[-1] == target)
                before = _m.parse(out[at - 1]) if at else None
                if at is not None and refs == 1 and before and before[0] in ("jmp", "ret", "retf") \
                        and at + 1 < len(out) and (r := _m.parse(out[at + 1])) and r[0] == "cmp" and r[1][0] == operand:
                    nxt = at + 1
            if nxt is None or nxt + 1 >= len(out) or not (r := _m.parse(out[nxt + 1])) or r[0] not in ("je", "jne") \
                    or not re.fullmatch(r"-?\d+", _m._must_parse(out[nxt])[1][1]) \
                    or _m._must_parse(out[nxt])[1][1] in {_m._must_parse(out[c])[1][1] for c in chain}:  # a `case` never repeats a label
                break
            chain.append(nxt)
            k = nxt
        if len(chain) < 2 or not _m.dead(out, i, {"ax"}):
            i += 1
            continue
        for c in chain:
            out[c] = f"\tcmp\tal,{_m._must_parse(out[c])[1][1]}"
        out.insert(i, f"\tmov\tal,{operand}")
        i += 2  # an arm may hold a chain of its own
    return out


def for_entry(body: list[str]) -> list[str]:
    """Hoist `for` entry test before store (`mov ax,K; cmp ax,E; jg O; mov I,ax`) for frame word `I` not referenced by `E` (excludes `jle X; jmp O`)."""
    out = list(body)
    for i in range(len(out) - 3):
        a, b, c, d = (_m.parse(x) for x in out[i:i + 4])
        if not (a and b and c and d and a[0] == "mov" and b[0] == "mov" and c[0] == "cmp" and len(a[1]) == 2):
            continue
        var, start = a[1]
        if not (re.fullmatch(r"word ptr \[bp[-+]\d+\]", var) and re.fullmatch(r"-?\d+", start)
                and b[1] == ["ax", var] and c[1][0] == "ax" and var not in c[1][1]
                and d[0] in ("jg", "jl", "ja", "jb", "jge", "jle", "jae", "jbe")
                and not (i + 5 < len(out) and (e := _m.parse(out[i + 4])) and e[0] == "jmp"
                        and (m := _m.LABEL.match(out[i + 5])) and m.group(1) == d[1][0].split()[-1])):
            continue
        first = "\txor\tax,ax" if start == "0" else f"\tmov\tax,{start}"
        out[i:i + 4] = [first, out[i + 2], out[i + 3], f"\tmov\t{var},ax"]
    return out


def counted_loop_entry(lines: list[str]) -> list[str]:
    """Like `for_entry` for `I = K; if (I > E) goto out; goto body; next: I++; body:` with any start value and jump form (step identifies the loop)."""
    out = list(lines)
    for i in range(len(out) - 8):
        store = _m.parse(out[i])
        if not (store and store[0] == "mov" and re.fullmatch(r"(word|byte) ptr (\[bp-\d+\]|DGROUP:\w+)", store[1][0])
                and re.fullmatch(r"ax|al|-?\d+", store[1][1])):
            continue
        var, start = store[1]
        ax = "al" if var.startswith("byte") else "ax"
        test, at = _m.parse(out[i + 1]), i + 2  # a constant E: Borland compares I in memory
        if test and test[0] == "cmp" and test[1][0] == var and re.fullmatch(r"-?\d+", test[1][1]):
            compare = f"\tcmp\t{ax},{test[1][1]}"
        else:
            test, at, compare = _m.parse(out[i + 2]), i + 3, out[i + 2]
            if _m.parse(out[i + 1]) != ("mov", [ax, var]) or not test or test[0] != "cmp" or test[1][0] != ax or var in test[1][1]:
                continue
        jump, end = _m.parse(out[at]), at + 1
        if not jump or jump[0] not in _m.INVERSE:
            continue
        while end < len(out) and (_m.LABEL.match(out[end]) or (_m.parse(out[end]) or ("",))[0] == "jmp"):
            end += 1
        if end >= len(out) or _m.parse(out[end]) not in (("inc", [var]), ("dec", [var])):
            continue
        near, after = out[at:end], end + 1  # the jumps and labels between the test and the step
        while after < len(out) and _m.LABEL.match(out[after]):
            after += 1
        inside = {lm.group(1) for x in out[end + 1:after] + near if (lm := _m.LABEL.match(x))}
        targets = [(_m.parse(x) or ("", [""]))[1][0].split()[-1] for x in near if _m.parse(x)]
        leave = [t for t in targets if t not in inside]
        body_m = _m.LABEL.match(out[end + 1]) if after > end + 1 else None
        if len(set(leave)) != 1 or body_m is None:
            continue
        exits = _m.INVERSE[jump[0]] if targets[0] in inside else jump[0]
        labels = near[max(k for k, x in enumerate(near) if _m.parse(x)) + 1:]
        body_label = body_m.group(1)
        load = [] if start == ax else [f"\tmov\t{ax},{start}"]
        out[i:end] = load + [compare, f"\t{exits}\t{leave[0]}", f"\tmov\t{var},{ax}", f"\tjmp\t{body_label}"] + labels
    return out


def shared_exit(lines: list[str]) -> list[str]:
    """`jcc A; ...; jcc B; A: jmp X; B:`: Borland sends every failed term of a condition to one long jump; Delphi gives
    each its own (`jcc X`, which wasm expands when X is out of range)."""
    out = list(lines)
    for i in range(1, len(out) - 2):
        a, last, b = _m.LABEL.match(out[i]), _m.parse(out[i - 1]), _m.LABEL.match(out[i + 2])
        q = _m.parse(out[i + 1])
        if not (a and b and last and last[0] in _m.INVERSE and last[1][0].split()[-1] == b.group(1)
                and q and q[0] == "jmp" and not q[1][0].startswith(("word ptr", "far ptr"))):
            continue
        if i > 2 and (r := _m.parse(out[i - 3])) and r[0] in _m.INVERSE and (r := _m.parse(out[i - 2])) and r[1][0] in ("al", "ax"):
            continue  # the tests of a `case` with an empty arm
        uses = [k for k, x in enumerate(out) if k != i and re.search(rf"{re.escape(a.group(1))}(?![\w@])", x)]
        if uses and all(k < i and (r := _m.parse(out[k])) and r[0] in _m.INVERSE for k in uses):
            for k in uses:
                out[k] = f"\t{_m._must_parse(out[k])[0]}\t{q[1][0].split()[-1]}"
            out[i - 1:i + 2] = [f"\t{_m.INVERSE[last[0]]}\t{q[1][0].split()[-1]}"]
            return shared_exit(out)
    return out


def arm_ends(lines: list[str]) -> list[str]:
    """Drops the instructions arms.py and results.py add. One that is all of an arm before its `goto` keeps Delphi's `jcc over; jmp L`:
    the label over the jump becomes a statement label, which `collapse_branches` and `jump_to_next` leave alone."""
    out: list[str] = []
    for i, x in enumerate(lines):
        if not re.fullmatch(r"\tmov\tcx,-?(2[89]|3[012])\d{3}", x):
            out.append(x)
            continue
        test, leave = _m.parse(out[-1]) if out else None, _m.parse(lines[i + 1]) if i + 1 < len(lines) else None
        n = int(x.rsplit(",", 1)[1]) & 0xFFFF
        if n >= 0x7C00 and leave and leave[0] == "jmp" and (at := _m.label_index(lines, leave[1][0].split()[-1])) is not None and at > i:
            label = f"EXIT{n}_{len(lines) - i}"  # a label of its own, which `unthread` leaves alone
            _m.STATEMENT_LABELS.add(label)
            return out + [f"\tjmp\t{label}"] + arm_ends([*lines[i + 2:at], f"{label}:", *lines[at:]])
        if test and leave and test[0] in _m.INVERSE and leave[0] == "jmp" and i + 2 < len(lines) \
                and lines[i + 2] == f"{test[1][0].split()[-1]}:":
            over = f"OVER{int(x.rsplit(',', 1)[1]) & 0xFFFF}_{len(lines) - i}"  # its source line and place: unique in the file
            out[-1] = f"\t{test[0]}\t{over}"
            lines = [*lines[:i + 2], f"{over}:", *lines[i + 2:]]
            return out + arm_ends(lines[i + 1:])
    return out


def pretested_loops(lines: list[str]) -> list[str]:
    """Rotate bottom-tested `while`/`for` (`load; jmp T; B: S; next; T: [store;] test; jne B`) to Delphi's top-tested shape (`load; [store;] T: test; je O; S; next; [store;] jmp T; O:`)."""
    out = list(lines)
    i = 0
    while i < len(out) - 1:
        enter, top = _m.parse(out[i]), _m.LABEL.match(out[i + 1])
        if not (enter and enter[0] == "jmp" and top):
            i += 1
            continue
        test, body = enter[1][0].split()[-1], top.group(1)
        at = next((k for k in range(i + 2, len(out)) if out[k] == f"{test}:" or re.search(r"\bendp\b", out[k])), len(out) - 1)
        end, last = at + 1, None
        back = re.compile(rf"{re.escape(body)}(?![\w@])")
        while end < len(out):
            q = _m.parse(out[end])
            label = _m.LABEL.match(out[end]) if not q else None
            if not q and not label:
                break
            if label and not label[1].startswith("@@"):  # a label of the condition itself: only the condition jumps there
                named = re.compile(rf"{re.escape(label[1])}(?![\w@])")
                if any(_m.parse(x) and named.search(x) and not at < n < end for n, x in enumerate(out)):
                    break
            if q and q[0] in _m.INVERSE:
                target = q[1][0].split()[-1]
                skips = _m.parse(out[end + 1]) if end + 2 < len(out) and out[end + 2] == f"{target}:" else None
                skips_jmp = skips if skips is not None and skips[0] == "jmp" else None
                if body in (target, skips_jmp[1][0].split()[-1] if skips_jmp else None):
                    last = (end, skips_jmp, q[0])
                    if not any(_m.parse(x) and back.search(x) for x in out[end + (2 if skips_jmp else 1):]):
                        break
            end += 1
        if last is None:
            i += 1
            continue
        end, far, jump = last
        condition = out[at + 1:end]
        if not condition:
            i += 1
            continue
        store = list(itertools.takewhile(lambda x: (q := _m.parse(x)) and q[0] == "mov" and _m.is_mem(q[1][0]) and q[1][1] in ("ax", "dx"), condition))
        if not store and (q := _m.parse(condition[0])) and q[0] in ("inc", "dec") and _m.is_mem(q[1][0]):
            store = condition[:1]  # `for (X--; C; X--)`
        named = re.compile(rf"{re.escape(test)}(?![\w@])")
        others = [n for n, x in enumerate(out) if n != i and _m.parse(x) and named.search(x)]
        early = [x for x in condition if _m.parse(x) and back.search(x)]  # `Hi > A || Hi == A && Lo >= B`
        external_body = any(_m.parse(x) and back.search(x) for n, x in enumerate(out) if n < i or n > end + (2 if far else 0))
        if out[at] != f"{test}:" or external_body or others and (store or not all(n < at for n in others)) \
                or early and (store or not all(_m._must_parse(x)[0] in _m.INVERSE for x in early)):
            i += 1
            continue
        leave, turn = f"{test}o", f"{test}e"  # an arm of the body ends at `turn`, Delphi's jump back
        _m.STATEMENT_LABELS.update({test, leave, turn})
        statements = [f"{body}:"] * bool(early) + [named.sub(turn, x) if _m.parse(x) else x for x in out[i + 2:at]] \
            + [f"{turn}:"] * any(n > i for n in others)
        far_target = _m._must_parse(out[end])[1][0].split()[-1] if far else None
        keep_target = far_target is not None and any(
            n != end and _m.parse(x) and re.search(rf"{re.escape(far_target)}(?![\w@])", x) for n, x in enumerate(out)
        )
        out[i:end + (2 if keep_target else 3 if far else 1)] = [
            *store, f"{test}:", *condition[len(store):], f"\t{jump if far else _m.INVERSE[jump]}\t{leave}",
            *statements, *store, f"\tjmp\t{test}", f"{leave}:",
        ]
        i += len(store) + 1
    return out


def inline_parts(lines: list[str], parts: set[str]) -> list[str]:
    """Extract `static` helper parts (for functions too long for Borland) as `PARTn_NAME` operating on caller frame slots and substituted frame/const args; `main` rewrites each before `splice_parts` inlines them (parts do not mutate params and may call earlier parts)."""
    bodies: dict[str, tuple[list[str], int]] = {}
    frames: dict[str, str] = {}
    apart: list[str] = []
    copies = itertools.count(1)

    def expand(code: list[str], whole: bool = False) -> list[str]:
        done: list[str] = []
        for x in code:
            q = _m.parse(x)
            part = bodies.get(q[1][0].split()[-1]) if q and q[0] == "call" else None
            if part is None or q is None:
                done.append(x)
                continue
            far = bool(done) and _m.parse(done[-1]) == ("push", ["cs"])
            if far:
                done.pop()
            text, words = part
            arguments: list[str] = []
            while len(arguments) < words:
                y = _m.parse(done[-1])
                if y is None or y[0] != "push" or not re.fullmatch(r"word ptr \[bp[+-]\d+\]|-?\d+", y[1][0]):
                    raise SystemExit(f"{q[1][0]}: an argument that is neither in the caller's frame nor a constant")
                arguments.append(y[1][0])
                done.pop()
            first, copy = 6 if far else 4, next(copies)

            def argument(m: re.Match[str], first: int = first, arguments: list[str] = arguments) -> str:
                at, value = int(m[2]) - first, arguments[(int(m[2]) - first) // 2]
                if not value.startswith("word"):
                    return value if m[1] == "word" and not at % 2 else m[0]
                return f"{m[1]} ptr [bp{int(value[12:-1]) + at % 2:+d}]"

            caller, name = done, q[1][0].split()[-1]
            if whole and name in frames:
                done = []
            for y in text:
                if y.lstrip().startswith(";"):
                    done.append(y)
                    continue
                y = re.sub(r"\b(word|byte|dword) ptr \[bp\+(\d+)\]", argument, y)
                y = re.sub(r"@(\d+)(?=:|$)", lambda m, copy=copy: f"@{copy}00{m[1]}", y)
                value, store = _m.parse(done[-1]) if done else None, _m.parse(y)
                if value and store and value[0] == store[0] == "mov" and re.fullmatch(r"-?\d+", value[1][1]) \
                        and value[1][0] == store[1][1] and "ptr" in store[1][0]:
                    done[-1] = f"\tmov\t{store[1][0]},{value[1][1]}"  # a constant, stored
                elif value and store and value[0] == store[0] == "mov" and len(done) > 1 and (high := _m.parse(done[-2])) \
                        and high[0] == "mov" and all(re.fullmatch(r"-?\d+", z[1][1]) for z in (high, value)) \
                        and store[1][1] == high[1][0] != value[1][0] and "ptr" in store[1][0]:
                    done[-2:] = [f"\tmov\t{store[1][0]},{high[1][1]}", done[-1]]  # a LongInt's high word; the low one follows
                else:
                    done.append(y)
            if whole and name in frames:
                part_name = f"PART{copy}_{name}"
                apart.extend([f"{part_name}\tproc\tfar", frames[name], *done, "\tleave\t", "\tret\t", f"{part_name}\tendp"])
                done = [*caller, f"\tcall\tfar ptr {part_name}"]
        return done

    out: list[str] = []
    name = ""
    for x in lines:
        if re.search(r"\bproc\b", x) and x.split()[0] in parts:
            name = x.split()[0]
            body: list[str] = []
        elif not name:
            out.append(x)
        elif re.search(r"\bendp\b", x):
            body = [y for y in body if y not in ("\tpush\tsi", "\tpop\tsi")]  # a value (part_value) or an address, for DI
            code = [k for k, y in enumerate(body) if _m.parse(y)]
            head, tail = [_m._must_parse(body[k]) for k in code[:2]], [_m._must_parse(body[k]) for k in code[-2:]]
            framed = head[0][0] == "enter"
            first = code[0 if framed else 1] + 1
            if not framed and head != [("push", ["bp"]), ("mov", ["bp", "sp"])] or tail[1][0] not in ("ret", "retf") \
                    or tail[0] != (("leave", []) if framed else ("pop", ["bp"])) \
                    or any(re.search(r"\b(di|sp)\b", y) for y in body[first:code[-2]] if _m.parse(y)):
                raise SystemExit(f"{name}: a static routine with saved registers")
            if framed:
                frames[name] = body[code[0]]
            bodies[name] = expand(body[first:code[-2]]), int((tail[1][1] or ["0"])[0] or 0) // 2
            name = ""
        else:
            body.append(x)
    whole = expand([y for y in out if not (m := re.fullmatch(r"\w+\tequ\t(\w+)", y)) or m[1] not in bodies], whole=True)
    return apart + whole


def splice_parts(lines: list[str]) -> list[str]:
    """The rewritten PARTn_NAME procedures of `inline_parts`, without entry and exit, in place of their calls."""
    parts: dict[str, list[str]] = {}
    out: list[str] = []
    part: list[str] | None = None
    for x in lines:
        if m := re.fullmatch(r"(PART\d+_\w+)\t(proc\tfar|endp)", x):
            if m[2] == "endp":
                code = [k for k, y in enumerate(part or []) if _m.parse(y)]
                part = (part or [])[code[0] + 1:code[-2]]
                parts[m[1]], part = part, None
            else:
                part = []
        elif part is not None:
            part.append(x)
        elif (m := re.fullmatch(r"\tcall\tfar ptr (PART\d+_\w+)", x)) and m[1] in parts:
            out.extend(parts[m[1]])
        else:
            out.append(x)
    return unshort_jumps(out) if parts else out
