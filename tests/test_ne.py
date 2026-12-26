"""Tests for the standalone 16-bit NE image and relocation parser."""

from __future__ import annotations

import struct
from pathlib import Path

import pytest

from pas2bcc.ne import (
    ADDITIVE_FLAG,
    CHAIN_END,
    SEG_ITERATED,
    SEGMENT_HAS_RELOCATIONS,
    SOURCE_FAR_POINTER,
    SOURCE_SELECTOR,
    TARGET_IMPORT_ORDINAL,
    TARGET_INTERNAL,
    NeImage,
    NeParseError,
    logical_segment_bytes,
    read_segment_fixups,
    walk_fixup_chain,
)


def _build_ne(
    segments: list[tuple[bytes, int, list[tuple[int, int, int, int, int]]]],
    *,
    align_shift: int = 4,
) -> bytes:
    """Build a minimal valid 16-bit NE executable in memory.

    Each entry in `segments` is `(raw_bytes, flags, reloc_records)` where each reloc record is
    `(source, flags, location, target1, target2)`. An empty `raw_bytes` with `flags == 0` produces
    an off-disk segment (sector offset 0).
    """
    sector = 1 << (align_shift or 9)
    mz = bytearray(0x40)
    mz[0:2] = b"MZ"
    ne_offset = 0x40
    struct.pack_into("<I", mz, 0x3C, ne_offset)

    seg_table_rel = 0x40
    ne_header = bytearray(0x40)
    ne_header[0:2] = b"NE"
    struct.pack_into("<H", ne_header, 0x1C, len(segments))
    struct.pack_into("<H", ne_header, 0x22, seg_table_rel)
    struct.pack_into("<H", ne_header, 0x32, align_shift)

    seg_table = bytearray(len(segments) * 8)
    body = bytearray()
    base_offset = ne_offset + len(ne_header) + len(seg_table)

    def align_pos() -> int:
        pos = base_offset + len(body)
        rem = pos % sector
        if rem:
            body.extend(bytes(sector - rem))
        return base_offset + len(body)

    for idx, (raw, flags, relocs) in enumerate(segments):
        if not raw and not (flags & SEGMENT_HAS_RELOCATIONS):
            struct.pack_into("<HHHH", seg_table, idx * 8, 0, 0, flags, 0x20)
            continue
        file_off = align_pos()
        sector_off = file_off // sector
        length = len(raw)
        seg_flags = flags | (SEGMENT_HAS_RELOCATIONS if relocs else 0)
        struct.pack_into(
            "<HHHH",
            seg_table,
            idx * 8,
            sector_off,
            0 if length == 0x10000 else length,
            seg_flags,
            0 if length == 0x10000 else length,
        )
        body.extend(raw)
        if relocs:
            body.extend(struct.pack("<H", len(relocs)))
            for source, rflags, location, t1, t2 in relocs:
                body.extend(struct.pack("<BBHHH", source, rflags, location, t1, t2))

    return bytes(mz + ne_header + seg_table + body)


def test_parse_segments_and_relocation_chains(tmp_path: Path) -> None:
    # Two chained far-call selector fixups at offsets 3 and 9, plus one additive import far pointer at 12.
    code = bytearray(18)
    code[0] = 0x9A
    struct.pack_into("<H", code, 3, 9)  # chain link 3 -> 9
    code[6] = 0x9A
    struct.pack_into("<H", code, 9, CHAIN_END)  # chain end
    code[11] = 0x9A

    raw_ne = _build_ne([
        (
            bytes(code),
            0,
            [
                (SOURCE_SELECTOR, TARGET_INTERNAL, 3, 2, 0),
                (SOURCE_FAR_POINTER, TARGET_IMPORT_ORDINAL | ADDITIVE_FLAG, 12, 1, 7),
            ],
        ),
        (b"\x03\x00\x02\x00AB", SEG_ITERATED, []),
        (b"", 0, []),  # off-disk BSS segment
    ])
    exe = tmp_path / "sample.exe"
    exe.write_bytes(raw_ne)

    image = NeImage(exe)
    assert image.seg_count == 3
    assert image.align == 16
    assert len(image.segment_records) == 3
    assert image.segment_records[0].on_disk is True
    assert image.segment_records[1].is_iterated is True
    assert image.segment_records[2].on_disk is False
    assert image.seg_bytes(2) == b""

    assert logical_segment_bytes(image, 0) == bytes(code)
    assert logical_segment_bytes(image, 1) == b"ABABAB"

    raw_fixups = image.fixup_records(0)
    assert len(raw_fixups) == 2
    assert raw_fixups[0][0] == 3
    assert raw_fixups[0][1].address_type == SOURCE_SELECTOR
    assert raw_fixups[0][1].target == 2
    assert raw_fixups[1][0] == 12
    assert raw_fixups[1][1].relocation_type == (TARGET_IMPORT_ORDINAL | ADDITIVE_FLAG)

    expanded = read_segment_fixups(image.data, image.segment_records[0], image.seg_bytes(0))
    assert set(expanded) == {3, 9, 12}
    assert expanded[3].source == SOURCE_SELECTOR and expanded[3].target1 == 2 and not expanded[3].additive
    assert expanded[9] == expanded[3]
    assert expanded[12].source == SOURCE_FAR_POINTER and expanded[12].target1 == 1 and expanded[12].target2 == 7
    assert expanded[12].additive is True and expanded[12].width == 4


def test_walk_fixup_chain_handles_cycles_and_bounds() -> None:
    # 0 -> 2 -> 0 (cycle)
    cyclic = struct.pack("<HH", 2, 0)
    assert list(walk_fixup_chain(cyclic, 0)) == [0, 2]
    # out-of-bounds offset stops immediately
    assert list(walk_fixup_chain(b"\xff\xff", 4)) == []


def test_invalid_ne_headers_raise_ne_parse_error() -> None:
    with pytest.raises(NeParseError, match="MZ"):
        NeImage.from_bytes(Path("bad.exe"), b"not an exe")

    bad_magic = bytearray(0x80)
    bad_magic[0:2] = b"MZ"
    struct.pack_into("<I", bad_magic, 0x3C, 0x40)
    bad_magic[0x40:0x42] = b"PE"
    with pytest.raises(NeParseError, match="not an NE"):
        NeImage.from_bytes(Path("pe.exe"), bytes(bad_magic))

    bad_shift = bytearray(0x80)
    bad_shift[0:2] = b"MZ"
    struct.pack_into("<I", bad_shift, 0x3C, 0x40)
    bad_shift[0x40:0x42] = b"NE"
    struct.pack_into("<H", bad_shift, 0x40 + 0x32, 20)
    with pytest.raises(NeParseError, match="alignment_shift"):
        NeImage.from_bytes(Path("shift.exe"), bytes(bad_shift))
