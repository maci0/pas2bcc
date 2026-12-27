"""Tests for `pas2bcc.callees`: relocation, callee, and jump-table verification."""

from __future__ import annotations

import struct
from pathlib import Path

import pytest

from pas2bcc.callees import (
    FAR_CALL,
    NEAR_CALL,
    SOURCE_FAR_POINTER,
    SOURCE_SELECTOR,
    main as callees_main,
    verify_callees,
)
from pas2bcc.ne import SEGMENT_HAS_RELOCATIONS, TARGET_IMPORT_ORDINAL, TARGET_INTERNAL


def _omf_record(kind: int, body: bytes) -> bytes:
    return bytes([kind]) + struct.pack("<H", len(body) + 1) + body + b"\0"


def _omf_name(text: str) -> bytes:
    return bytes([len(text)]) + text.encode("ascii")


def _build_ne(segments: list[tuple[bytes, int, list[tuple[int, int, int, int, int]]]]) -> bytes:
    """Build a minimal valid 16-bit NE executable with segments and relocation tables."""
    align_shift = 4
    sector = 1 << align_shift
    mz = bytearray(0x40)
    mz[0:2] = b"MZ"
    ne_offset = 0x40
    struct.pack_into("<I", mz, 0x3C, ne_offset)

    ne_header = bytearray(0x40)
    ne_header[0:2] = b"NE"
    struct.pack_into("<H", ne_header, 0x1C, len(segments))
    struct.pack_into("<H", ne_header, 0x22, 0x40)
    struct.pack_into("<H", ne_header, 0x32, align_shift)

    seg_table = bytearray(len(segments) * 8)
    body = bytearray()
    base_offset = ne_offset + len(ne_header) + len(seg_table)

    for idx, (raw, flags, relocs) in enumerate(segments):
        pos = base_offset + len(body)
        rem = pos % sector
        if rem:
            body.extend(bytes(sector - rem))
        file_off = base_offset + len(body)
        seg_flags = flags | (SEGMENT_HAS_RELOCATIONS if relocs else 0)
        struct.pack_into("<HHHH", seg_table, idx * 8, file_off // sector, len(raw), seg_flags, len(raw))
        body.extend(raw)
        if relocs:
            body.extend(struct.pack("<H", len(relocs)))
            for source, rflags, location, t1, t2 in relocs:
                body.extend(struct.pack("<BBHHH", source, rflags, location, t1, t2))
    return bytes(mz + ne_header + seg_table + body)


def _write_unit(
    tmp_path: Path,
    *,
    ne_code: bytes,
    ne_relocs: list[tuple[int, int, int, int, int]],
    omf_bytes: bytes,
    c_text: str,
) -> tuple[Path, Path, Path, Path]:
    tmp_path.mkdir(parents=True, exist_ok=True)
    exe = tmp_path / "orig.exe"
    exe.write_bytes(_build_ne([(ne_code, 0, ne_relocs)]))
    c_root = tmp_path / "c"
    (c_root / "game").mkdir(parents=True, exist_ok=True)
    (c_root / "game" / "demo.c").write_text(c_text, encoding="latin-1")
    work = tmp_path / "work"
    work.mkdir(exist_ok=True)
    (work / "demo-s.obj").write_bytes(omf_bytes)
    return exe, c_root, work, work / "symbols.txt"


def test_verify_callees_missing_obj_raises(tmp_path: Path) -> None:
    exe = tmp_path / "orig.exe"
    exe.write_bytes(_build_ne([(b"\xCB", 0, [])]))
    c_root = tmp_path / "c"
    (c_root / "game").mkdir(parents=True)
    (c_root / "game" / "demo.c").write_text("/* DEMO.PAS: test */\n/* ADDRESS: MAIN 0x00000000 */\nvoid F(void) {}\n")
    work = tmp_path / "work"
    work.mkdir()
    with pytest.raises(SystemExit, match="demo-s.obj missing"):
        verify_callees(original_exe=exe, c_root=c_root, work_dir=work, symbols_path=work / "symbols.txt")


def test_verify_callees_resolves_imports_internal_near_data_and_proc_ptr(tmp_path: Path) -> None:
    # Routine F at seg 1 offset 0x0000 (28 bytes):
    #   0: 9A 00 00 00 00          call far IMPFN         (import ordinal 1:7, far ptr fixup at 1)
    #   5: 9A 34 12 00 00          call far INTFN         (internal seg 2:0x1234, selector fixup at 8)
    #  10: E8 0F 00                call near HELPER       (rel16 +15 -> 10 + 3 + 15 = 0x1C)
    #  13: A1 04 00                mov ax, [GVAR+4]       (DS offset 0x0104 - disp 4 = 0x0100)
    #  16: B8 78 56 BA 00 00       mov ax, off; mov dx, seg PROC_PTR (seg 3:0x5678, off@17, sel@20)
    #  22: FF 26 1A 00             jmp word ptr cs:[jt]   (self-segment jump table at 0x1A -> target 0x0000)
    #  26: 00 00                   dw 0x0000              (jump table entry -> F+0)
    # Routine HELPER at seg 1 offset 0x001C (1 byte): CB (retf)
    ne_code = (
        bytes([FAR_CALL, 0xFF, 0xFF, 0, 0])
        + bytes([FAR_CALL, 0x34, 0x12, 0xFF, 0xFF])
        + bytes([NEAR_CALL, 0x0F, 0x00])
        + bytes([0xA1, 0x04, 0x01])  # original DS word = 0x0104
        + bytes([0xB8, 0x78, 0x56, 0xBA, 0xFF, 0xFF])
        + bytes([0xFF, 0x26, 0x1A, 0x00])
        + struct.pack("<H", 0x0000)
        + b"\xCB"
    )
    ne_relocs = [
        (SOURCE_FAR_POINTER, TARGET_IMPORT_ORDINAL, 1, 1, 7),
        (SOURCE_SELECTOR, TARGET_INTERNAL, 8, 2, 0),
        (SOURCE_SELECTOR, TARGET_INTERNAL, 20, 3, 0),
    ]
    omf_code = (
        bytes([FAR_CALL, 0, 0, 0, 0])
        + bytes([FAR_CALL, 0, 0, 0, 0])
        + bytes([NEAR_CALL, 0, 0])
        + bytes([0xA1, 0x04, 0x00])  # C displacement = 4
        + bytes([0xB8, 0, 0, 0xBA, 0, 0])
        + bytes([0xFF, 0x26, 0x1A, 0x00])
        + struct.pack("<H", 0x0000)
        + b"\xCB"
    )
    # EXTDEF: 1=IMPFN, 2=INTFN, 3=HELPER, 4=GVAR, 5=PROCPTR
    extdef = _omf_record(
        0x8C,
        b"".join(_omf_name(n) + b"\0" for n in ("IMPFN", "INTFN", "HELPER", "GVAR", "PROCPTR")),
    )
    # PUBDEF: F @ 0x0000, HELPER @ 0x001C
    pubdef = _omf_record(0x90, b"\0\x01" + _omf_name("F") + struct.pack("<H", 0) + b"\0"
                         + _omf_name("HELPER") + struct.pack("<H", 0x1C) + b"\0")
    ledata = _omf_record(0xA0, b"\x01\0\0" + omf_code)
    # FIXUPP entries:
    #   loc 1:  far ptr (3), seg-rel -> 0xCC, 0x01, 0x56, 1 (IMPFN)
    #   loc 6:  far ptr (3), seg-rel -> 0xCC, 0x06, 0x56, 2 (INTFN)
    #   loc 11: offset (1), self-rel -> 0x84, 0x0B, 0x56, 3 (HELPER)
    #   loc 14: offset (1), seg-rel  -> 0xC4, 0x0E, 0x56, 4 (GVAR)
    #   loc 17: offset (1), seg-rel  -> 0xC4, 0x11, 0x56, 5 (PROCPTR)
    #   loc 20: seg (2),    seg-rel  -> 0xC8, 0x14, 0x56, 5 (PROCPTR)
    #   loc 24: offset (1), seg-rel, SEGDEF 1 -> 0xC4, 0x18, 0x54, 1
    #   loc 26: offset (1), seg-rel, SEGDEF 1 -> 0xC4, 0x1A, 0x54, 1
    fixupp = _omf_record(
        0x9C,
        bytes([
            0xCC, 0x01, 0x56, 0x01,
            0xCC, 0x06, 0x56, 0x02,
            0x84, 0x0B, 0x56, 0x03,
            0xC4, 0x0E, 0x56, 0x04,
            0xC4, 0x11, 0x56, 0x05,
            0xC8, 0x14, 0x56, 0x05,
            0xC4, 0x18, 0x54, 0x01,
            0xC4, 0x1A, 0x54, 0x01,
        ]),
    )
    c_text = (
        "/* DEMO.PAS: test */\n"
        "/* ADDRESS: MAIN 0x00000000 */\nvoid F(void) {}\n"
        "/* ADDRESS: MAIN 0x0000001c */\nvoid HELPER(void) {}\n"
    )
    exe, c_root, work, symbols = _write_unit(
        tmp_path,
        ne_code=ne_code,
        ne_relocs=ne_relocs,
        omf_bytes=extdef + pubdef + ledata + fixupp,
        c_text=c_text,
    )
    rc = callees_main([
        "--original", str(exe),
        "--c-root", str(c_root),
        "--work", str(work),
        "--symbols", str(symbols),
    ])
    assert rc == 0
    lines = set(symbols.read_text(encoding="latin-1").splitlines())
    assert lines == {
        "GVAR 3 0x0 0x100",
        "HELPER 0 0x1 0x1c",
        "IMPFN 1 0x1 0x7",
        "INTFN 0 0x2 0x1234",
        "PROCPTR 0 0x3 0x5678",
    }


def test_verify_callees_detects_conflicts_reloc_and_table_mismatches(tmp_path: Path) -> None:
    # 1. Conflict: SAME called twice resolving to different import ordinals (1:7 vs 1:8)
    ne_code = bytes([FAR_CALL, 0, 0, 0, 0, FAR_CALL, 0, 0, 0, 0, 0xCB])
    omf_bytes = (
        _omf_record(0x8C, _omf_name("SAME") + b"\0")
        + _omf_record(0x90, b"\0\x01" + _omf_name("F") + b"\0\0\0")
        + _omf_record(0xA0, b"\x01\0\0" + ne_code)
        + _omf_record(0x9C, bytes([0xCC, 0x01, 0x56, 0x01, 0xCC, 0x06, 0x56, 0x01]))
    )
    c_text = "/* DEMO.PAS: test */\n/* ADDRESS: MAIN 0x00000000 */\nvoid F(void) {}\n"
    exe, c_root, work, symbols = _write_unit(
        tmp_path / "conflict",
        ne_code=ne_code,
        ne_relocs=[
            (SOURCE_FAR_POINTER, TARGET_IMPORT_ORDINAL, 1, 1, 7),
            (SOURCE_FAR_POINTER, TARGET_IMPORT_ORDINAL, 6, 1, 8),
        ],
        omf_bytes=omf_bytes,
        c_text=c_text,
    )
    assert verify_callees(original_exe=exe, c_root=c_root, work_dir=work, symbols_path=symbols) == 1
    assert not symbols.exists()

    # 2. Relocation mismatch: C has a far call at offset 1 but original NE has no relocation there
    exe2, c_root2, work2, symbols2 = _write_unit(
        tmp_path / "reloc_mismatch",
        ne_code=bytes([FAR_CALL, 0, 0, 0, 0, 0xCB]),
        ne_relocs=[],
        omf_bytes=(
            _omf_record(0x8C, _omf_name("G") + b"\0")
            + _omf_record(0x90, b"\0\x01" + _omf_name("F") + b"\0\0\0")
            + _omf_record(0xA0, b"\x01\0\0" + bytes([FAR_CALL, 0, 0, 0, 0, 0xCB]))
            + _omf_record(0x9C, bytes([0xCC, 0x01, 0x56, 0x01]))
        ),
        c_text=c_text,
    )
    assert verify_callees(original_exe=exe2, c_root=c_root2, work_dir=work2, symbols_path=symbols2) == 1

    # 3. Jump table word mismatch: original NE has 0x0002 where OMF table points to 0x0000
    jt_ne = bytes([0xFF, 0x26, 0x04, 0x00]) + struct.pack("<H", 0x0002)
    jt_omf = bytes([0xFF, 0x26, 0x04, 0x00]) + struct.pack("<H", 0x0000)
    exe3, c_root3, work3, symbols3 = _write_unit(
        tmp_path / "jt_mismatch",
        ne_code=jt_ne,
        ne_relocs=[],
        omf_bytes=(
            _omf_record(0x90, b"\0\x01" + _omf_name("F") + b"\0\0\0")
            + _omf_record(0xA0, b"\x01\0\0" + jt_omf)
            + _omf_record(0x9C, bytes([0xC4, 0x02, 0x54, 0x01, 0xC4, 0x04, 0x54, 0x01]))
        ),
        c_text=c_text,
    )
    assert verify_callees(original_exe=exe3, c_root=c_root3, work_dir=work3, symbols_path=symbols3) == 1
