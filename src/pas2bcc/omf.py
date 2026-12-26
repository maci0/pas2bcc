"""Read 16-bit OMF objects: code per public symbol and relocated byte positions."""

import re
import struct
from pathlib import Path

import capstone

LEDATA, LEDATA32, LIDATA, LIDATA32, PUBDEF, PUBDEF32, FIXUPP, FIXUPP32 = 0xA0, 0xA1, 0xA2, 0xA3, 0x90, 0x91, 0x9C, 0x9D
# FIXUPP location type -> bytes patched: low byte, offset, base, far pointer, high byte, loader offset.
FIXUP_WIDTH = {0: 1, 1: 2, 2: 2, 3: 4, 4: 1, 5: 2}
FRAME_EXPLICIT = 3
FRAME_NONE = 4
FAR_CALL = 0x9A


def index_field(data: bytes, pos: int) -> tuple[int, int]:
    if pos >= len(data):
        raise ValueError("truncated OMF index")
    if data[pos] & 0x80:
        if pos + 1 >= len(data):
            raise ValueError("truncated 2-byte OMF index")
        return ((data[pos] & 0x7F) << 8) | data[pos + 1], pos + 2
    return data[pos], pos + 1


def _next_record(raw: bytes, pos: int) -> tuple[int, bytes, int]:
    if pos + 3 > len(raw):
        raise ValueError("truncated OMF record header")
    kind, length = raw[pos], struct.unpack_from("<H", raw, pos + 1)[0]
    if length < 1 or pos + 3 + length > len(raw):
        raise ValueError(f"invalid OMF record length {length} at {pos:#x}")
    return kind, raw[pos + 3:pos + 2 + length], pos + 3 + length


def _fixup_positions(body: bytes, base: int) -> list[int]:
    """Byte positions (segment offsets) patched by one FIXUPP record."""
    out, p = [], 0
    while p < len(body):
        b = body[p]
        if not b & 0x80:  # THREAD subrecord: frame methods >= 4 carry no index; method 3 carries a 2-byte frame
            p += 1
            method = (b >> 2) & 7
            if b & 0x40:
                if method < FRAME_EXPLICIT:
                    _, p = index_field(body, p)
                elif method == FRAME_EXPLICIT:
                    p += 2
            else:
                if (method & 3) < FRAME_EXPLICIT:
                    _, p = index_field(body, p)
                else:
                    p += 2
            continue
        if p + 3 > len(body):
            raise ValueError("truncated OMF FIXUPP subrecord")
        where = base + (((b & 3) << 8) | body[p + 1])
        loc = (b >> 2) & 0xF
        if loc not in FIXUP_WIDTH:
            raise ValueError(f"unsupported OMF FIXUPP location {loc}")
        out.extend(range(where, where + FIXUP_WIDTH[loc]))
        fixdat = body[p + 2]
        p += 3
        if not fixdat & 0x80:
            fmethod = (fixdat >> 4) & 7
            if fmethod < FRAME_EXPLICIT:
                _, p = index_field(body, p)
            elif fmethod == FRAME_EXPLICIT:
                p += 2
        if not fixdat & 0x08:
            if (fixdat & 3) < FRAME_EXPLICIT:
                _, p = index_field(body, p)
            else:
                p += 2
        if not fixdat & 0x04:
            p += 2
    return out


LEADING = ""  # the name of the code before an object's first routine: that routine's jump tables


def read_omf(path: Path, leading: bool = False) -> dict[str, tuple[bytes, set[int], int]]:
    """Return `{name: (code, relocated_offsets, seg_offset)}` from a 16-bit OMF object (incl. `LEADING` if `leading=True`)."""
    raw = path.read_bytes()
    code: dict[int, bytearray] = {}
    relocated: dict[int, set[int]] = {}
    last = (0, 0)
    publics: list[tuple[int, int, str]] = []
    pos = 0
    while pos < len(raw):
        kind, body, pos = _next_record(raw, pos)
        if kind == LEDATA:
            seg, p = index_field(body, 0)
            offset = struct.unpack_from("<H", body, p)[0]
            buf = code.setdefault(seg, bytearray())
            data = body[p + 2:]
            buf[len(buf):] = bytes(max(0, offset + len(data) - len(buf)))
            buf[offset:offset + len(data)] = data
            last = (seg, offset)
        elif kind == LIDATA:
            last = (0, 0)
        elif kind == FIXUPP:
            if last[0]:
                relocated.setdefault(last[0], set()).update(_fixup_positions(body, last[1]))
        elif kind == PUBDEF:
            _, p = index_field(body, 0)
            seg, p = index_field(body, p)
            if seg == 0:
                p += 2
            while p < len(body):
                name = body[p + 1:p + 1 + body[p]].decode()
                p += 1 + body[p]
                offset = struct.unpack_from("<H", body, p)[0]
                _, p = index_field(body, p + 2)
                publics.append((seg, offset, name))
        elif kind in (LEDATA32, LIDATA32, PUBDEF32, FIXUPP32):
            raise ValueError("32-bit OMF record; compile 16-bit")
    out = {}
    publics.sort()
    if leading and publics and publics[0][1]:
        publics.insert(0, (publics[0][0], 0, LEADING))
    for i, (seg, offset, name) in enumerate(publics):
        seg_bytes = code.get(seg, b"")
        end = publics[i + 1][1] if i + 1 < len(publics) and publics[i + 1][0] == seg else len(seg_bytes)
        out[name] = (bytes(seg_bytes[offset:end]),
                     {x - offset for x in relocated.get(seg, ()) if offset <= x < end}, offset)
    return out


CASE_DISPATCH = b"\x2e\xff\xa7"  # jmp word ptr cs:[bx + table]


def _dispatched(code: bytes, routine: bytes) -> list[int]:
    """The jump tables the `case` dispatches of routine name, read at the same places of code."""
    return [int.from_bytes(code[m.end():m.end() + 2], "little")
            for m in re.finditer(re.escape(CASE_DISPATCH), routine) if m.end() + 2 <= len(code)]


def detached_tables(addresses: list[int], routines: list[tuple[str, tuple[bytes, set[int], int]]]) -> dict[int, int]:
    """Map `{i: cut}` where routine `i` ends with jump tables of routine `i+1` separated by a gap in the original."""
    out = {}
    for i in range(len(routines) - 1):
        (_, (code, _, start)), (_, (user, _, entry)) = routines[i], routines[i + 1]
        tables = [t for t in _dispatched(user, user) if start <= t < entry]
        if tables and addresses[i] + len(code) != addresses[i + 1]:
            out[i] = min(tables) - start
    return out


def table_places(original: bytes, address: int, user: tuple[bytes, set[int], int], end: int) -> list[tuple[int, int, int]]:
    """Locate contiguous jump-table runs of `address` in `original`: `[(obj_start, obj_stop, orig_offset)]`."""
    code, _, entry = user
    offset = address & 0xFFFF
    places: list[tuple[int, int, int]] = []
    pairs = zip(_dispatched(code, code), _dispatched(original[offset:], code), strict=True)
    for ours, theirs in sorted(set(pairs), reverse=True):
        if ours >= entry:
            raise SystemExit(f"{address:#x}: a jump table after the routine's entry")
        if places and theirs - ours == places[-1][2] - places[-1][0]:
            places[-1] = ours, places[-1][1], theirs
        else:
            places.append((ours, places[-1][0] if places else end, theirs))
    return places[::-1]


def mask_far_calls(code: bytes) -> bytes:
    md = capstone.Cs(capstone.CS_ARCH_X86, capstone.CS_MODE_16)
    out = bytearray(code)
    for ins in md.disasm(code, 0):
        if ins.bytes[0] == FAR_CALL:
            out[ins.address + 1:ins.address + 5] = b"\0\0\0\0"
    return bytes(out)


def mask(code: bytes, positions: set[int]) -> bytes:
    """Zero relocated bytes; the C object's FIXUPP positions apply to both sides."""
    return bytes(0 if i in positions else b for i, b in enumerate(code))


def listing(code: bytes) -> list[str]:
    md = capstone.Cs(capstone.CS_ARCH_X86, capstone.CS_MODE_16)
    return [f"{i.bytes.hex():<14} {i.mnemonic} {i.op_str}" for i in md.disasm(code, 0)]


EXTDEF, TARGET_SEGDEF, TARGET_EXTDEF = 0x8C, 0, 2
SEGMENT_TARGET = "@SEG"


def fixup_targets(path: Path) -> dict[str, list[tuple[int, str, int, bool]]]:
    """Return {public name or LEADING: [(position, external name or SEGMENT_TARGET, location type, segment-relative)]}
    per FIXUPP."""
    raw = path.read_bytes()
    externs: list[str] = []
    sites: dict[int, list[tuple[int, str, int, bool]]] = {}
    publics: list[tuple[int, int, str]] = []
    sizes: dict[int, int] = {}
    target_threads: dict[int, tuple[int, int]] = {}
    last = (0, 0)
    pos = 0
    while pos < len(raw):
        kind, body, pos = _next_record(raw, pos)
        if kind == EXTDEF:
            p = 0
            while p < len(body):
                externs.append(body[p + 1:p + 1 + body[p]].decode())
                p += 1 + body[p]
                _, p = index_field(body, p)
        elif kind == LEDATA:
            seg, p = index_field(body, 0)
            offset = struct.unpack_from("<H", body, p)[0]
            sizes[seg] = max(sizes.get(seg, 0), offset + len(body) - p - 2)
            last = (seg, offset)
        elif kind == LIDATA:
            last = (0, 0)
        elif kind == FIXUPP:
            p = 0
            while p < len(body):
                b = body[p]
                if not b & 0x80:
                    p += 1
                    method = (b >> 2) & 7
                    if b & 0x40:
                        if method < FRAME_EXPLICIT:
                            _, p = index_field(body, p)
                        elif method == FRAME_EXPLICIT:
                            p += 2
                    else:
                        tmethod = method & 3
                        if tmethod < FRAME_EXPLICIT:
                            tidx, p = index_field(body, p)
                            target_threads[b & 3] = (tmethod, tidx)
                        else:
                            p += 2
                            target_threads.pop(b & 3, None)
                    continue
                if p + 3 > len(body):
                    raise ValueError("truncated OMF FIXUPP subrecord")
                where = last[1] + (((b & 3) << 8) | body[p + 1])
                fixdat = body[p + 2]
                p += 3
                if not fixdat & 0x80:
                    fmethod = (fixdat >> 4) & 7
                    if fmethod < FRAME_EXPLICIT:
                        _, p = index_field(body, p)
                    elif fmethod == FRAME_EXPLICIT:
                        p += 2
                target = None
                if not fixdat & 0x08:
                    tmethod = fixdat & 3
                    if tmethod < FRAME_EXPLICIT:
                        index, p = index_field(body, p)
                    else:
                        index, p = 0, p + 2
                else:
                    th = target_threads.get(fixdat & 3)
                    tmethod, index = th if th is not None else (-1, 0)
                if tmethod == TARGET_EXTDEF:
                    if not (1 <= index <= len(externs)):
                        raise ValueError(f"EXTDEF index {index} out of range (1..{len(externs)})")
                    target = externs[index - 1]
                elif tmethod == TARGET_SEGDEF and index == last[0]:
                    target = SEGMENT_TARGET  # this object's own segment: code word + displacement is the offset
                if not fixdat & 0x04:
                    if target == SEGMENT_TARGET:
                        target += f"+{struct.unpack_from('<H', body, p)[0]}"
                    p += 2
                if target is not None and last[0]:
                    sites.setdefault(last[0], []).append((where, target, (b >> 2) & 0xF, bool(b & 0x40)))
        elif kind == PUBDEF:
            _, p = index_field(body, 0)
            seg, p = index_field(body, p)
            if seg == 0:
                p += 2
            while p < len(body):
                name = body[p + 1:p + 1 + body[p]].decode()
                p += 1 + body[p]
                offset = struct.unpack_from("<H", body, p)[0]
                _, p = index_field(body, p + 2)
                publics.append((seg, offset, name))
        elif kind in (LEDATA32, LIDATA32, PUBDEF32, FIXUPP32):
            raise ValueError("32-bit OMF record; compile 16-bit")
    out: dict[str, list[tuple[int, str, int, bool]]] = {}
    publics.sort()
    if publics and publics[0][1]:
        publics.insert(0, (publics[0][0], 0, LEADING))
    for i, (seg, offset, name) in enumerate(publics):
        end = publics[i + 1][1] if i + 1 < len(publics) and publics[i + 1][0] == seg else sizes.get(seg, 0)
        out[name] = [(x - offset, target, loc, rel) for x, target, loc, rel in sites.get(seg, ()) if offset <= x < end]
    return out
