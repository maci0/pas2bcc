"""Standalone 16-bit NE (New Executable) image and relocation parser."""

from __future__ import annotations

import itertools
import struct
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path

MZ_MAGIC = b"MZ"
NE_MAGIC = b"NE"
NE_HEADER_SIZE = 0x40
NE_SEGMENT_CAPACITY = 0x10000
MAX_BINARY_SIZE = 512 * 1024 * 1024

SEG_ITERATED = 0x0008
SEGMENT_HAS_RELOCATIONS = 0x0100
RELOCATION_RECORD_SIZE = 8
CHAIN_END = 0xFFFF

SOURCE_LOW_BYTE = 0
SOURCE_SELECTOR = 2
SOURCE_FAR_POINTER = 3
SOURCE_OFFSET = 5

TARGET_INTERNAL = 0
TARGET_IMPORT_ORDINAL = 1
TARGET_IMPORT_NAME = 2
TARGET_OS_FIXUP = 3
TARGET_MASK = 3
ADDITIVE_FLAG = 4

_SOURCE_WIDTH = {
    SOURCE_LOW_BYTE: 1,
    SOURCE_SELECTOR: 2,
    SOURCE_FAR_POINTER: 4,
    SOURCE_OFFSET: 2,
}
_DEFAULT_WIDTH = 2
_U16 = struct.Struct("<H")
_SEG_ENTRY = struct.Struct("<HHHH")
_FIXUP_ENTRY = struct.Struct("<BBHHH")


class NeParseError(ValueError):
    """Raised when an NE executable header, segment table, or relocation block is invalid."""


@dataclass(frozen=True, slots=True)
class NeHeader:
    """Core fields from the 16-bit NE header."""

    segment_count: int
    segment_table_offset: int
    alignment_shift: int

    @property
    def sector_size(self) -> int:
        return 1 << (self.alignment_shift or 9)


@dataclass(slots=True)
class NeSegment:
    """One entry from the NE segment table (1-based `index`)."""

    index: int
    file_offset: int
    length: int
    flags: int
    min_allocation: int
    on_disk: bool = True

    @property
    def is_iterated(self) -> bool:
        return bool(self.flags & SEG_ITERATED)

    @property
    def base_va(self) -> int:
        return (self.index - 1) << 16


@dataclass(frozen=True, slots=True)
class NeRawFixup:
    """One raw 8-byte relocation record as stored after a segment."""

    address_type: int
    relocation_type: int
    target: int
    addend: int


@dataclass(frozen=True, slots=True)
class NeFixup:
    """One fixed-up location of a segment after following relocation chains."""

    source: int
    flags: int
    target1: int
    target2: int
    additive: bool

    @property
    def width(self) -> int:
        return _SOURCE_WIDTH.get(self.source, _DEFAULT_WIDTH)


def _u16(data: bytes, offset: int) -> int:
    return _U16.unpack_from(data, offset)[0]


def parse_ne_header(data: bytes, ne_offset: int) -> NeHeader:
    """Parse and validate an NE header starting at `ne_offset`."""
    if ne_offset < 0 or ne_offset + NE_HEADER_SIZE > len(data):
        raise NeParseError("NE header truncated")
    if data[ne_offset : ne_offset + 2] != NE_MAGIC:
        raise NeParseError("not an NE executable")
    try:
        alignment_shift = _u16(data, ne_offset + 0x32)
        if alignment_shift > 16:
            raise NeParseError(f"corrupt NE alignment_shift {alignment_shift}")
        return NeHeader(
            segment_count=_u16(data, ne_offset + 0x1C),
            segment_table_offset=_u16(data, ne_offset + 0x22),
            alignment_shift=alignment_shift,
        )
    except (struct.error, IndexError) as exc:
        raise NeParseError("corrupt NE header") from exc


def read_ne_header(data: bytes) -> tuple[int, NeHeader]:
    """Read and validate the MZ stub pointer (`e_lfanew`) and NE header."""
    if len(data) < NE_HEADER_SIZE or data[:2] != MZ_MAGIC:
        raise NeParseError("NE image needs a complete MZ header")
    ne_offset = struct.unpack_from("<I", data, 0x3C)[0]
    return ne_offset, parse_ne_header(data, ne_offset)


def parse_segments(data: bytes, ne_offset: int, header: NeHeader) -> list[NeSegment]:
    """Parse the NE segment table into `NeSegment` entries."""
    sector = header.sector_size
    table_start = ne_offset + header.segment_table_offset
    max_by_bytes = max(0, (len(data) - table_start) // 8)
    if header.segment_count > max_by_bytes:
        raise NeParseError(
            f"corrupt NE segment table: count {header.segment_count} exceeds "
            f"{max_by_bytes} entries remaining in file"
        )
    segments: list[NeSegment] = []
    try:
        for i in range(header.segment_count):
            sector_off, length, flags, min_alloc = _SEG_ENTRY.unpack_from(data, table_start + i * 8)
            segments.append(
                NeSegment(
                    index=i + 1,
                    file_offset=sector_off * sector,
                    length=(length or NE_SEGMENT_CAPACITY) if sector_off else 0,
                    flags=flags,
                    min_allocation=min_alloc or NE_SEGMENT_CAPACITY,
                    on_disk=sector_off != 0,
                )
            )
    except (struct.error, IndexError, OverflowError) as exc:
        raise NeParseError("corrupt NE segment table") from exc
    on_disk = sorted((s for s in segments if s.on_disk), key=lambda s: s.file_offset)
    for prev, nxt in itertools.pairwise(on_disk):
        if nxt.file_offset < min(prev.file_offset + prev.length, len(data)):
            first, second = sorted((prev.index, nxt.index))
            raise NeParseError(
                f"corrupt NE segment table: segments {first} and {second} share file bytes"
            )
    return segments


class NeImage:
    """Physical 16-bit NE executable image. Segment indices are 0-based; NE selectors are 1-based."""

    def __init__(self, path: Path) -> None:
        size = path.stat().st_size
        if size > MAX_BINARY_SIZE:
            raise NeParseError(f"NE image too large ({size} bytes): {path}")
        self._load(path, path.read_bytes())

    @classmethod
    def from_bytes(cls, path: Path, data: bytes) -> NeImage:
        """Construct an `NeImage` from in-memory bytes without touching disk."""
        image = cls.__new__(cls)
        image._load(path, data)
        return image

    def _load(self, path: Path, data: bytes) -> None:
        self.path = path
        self.data = data
        self.header, header = read_ne_header(data)
        self.align = header.sector_size
        self.seg_count = header.segment_count
        self.segment_records = parse_segments(data, self.header, header)
        self.segments = [(s.file_offset, s.length, s.flags) for s in self.segment_records]
        for segment in self.segment_records:
            if segment.on_disk and segment.file_offset + segment.length > len(data):
                raise NeParseError(f"segment {segment.index} extends beyond the file")

    def seg_bytes(self, index: int) -> bytes:
        """Return stored bytes for 0-based segment `index` (without expanding iterated data)."""
        off, length, _ = self.segments[index]
        return self.data[off : off + length]

    def fixup_records(self, index: int) -> list[tuple[int, NeRawFixup]]:
        """Return `(source_offset, NeRawFixup)` pairs for 0-based segment `index`."""
        segment = self.segment_records[index]
        if not segment.flags & SEGMENT_HAS_RELOCATIONS:
            return []
        if not segment.on_disk:
            raise NeParseError(f"segment {index + 1} has fixups without stored bytes")
        start = segment.file_offset + segment.length
        limit = min(
            (s.file_offset for s in self.segment_records if s.on_disk and s.file_offset >= start),
            default=len(self.data),
        )
        if start + 2 > limit:
            raise NeParseError(f"segment {index + 1} has a truncated fixup count")
        count = _u16(self.data, start)
        end = start + 2 + count * RELOCATION_RECORD_SIZE
        if end > limit:
            raise NeParseError(f"segment {index + 1} has a truncated fixup block")
        return [
            (source, NeRawFixup(address_type, relocation_type, target, addend))
            for address_type, relocation_type, source, target, addend in _FIXUP_ENTRY.iter_unpack(
                memoryview(self.data)[start + 2 : end]
            )
        ]

    def fixups(self, index: int) -> list[NeRawFixup]:
        """Return raw fixup records for 0-based segment `index`."""
        return [fixup for _, fixup in self.fixup_records(index)]


def walk_fixup_chain(raw: bytes, location: int) -> Iterator[int]:
    """Yield source offsets in an NE relocation chain, stopping at `0xFFFF`, bounds, or cycles."""
    seen: set[int] = set()
    while location != CHAIN_END and 0 <= location <= len(raw) - 2 and location not in seen:
        yield location
        seen.add(location)
        location = _u16(raw, location)


def read_segment_fixups(
    data: bytes, segment: NeSegment, raw: bytes, *, limit: int | None = None
) -> dict[int, NeFixup]:
    """Expand a segment's relocation table into `{offset: NeFixup}` by following fixup chains."""
    if not segment.flags & SEGMENT_HAS_RELOCATIONS or not segment.on_disk:
        return {}
    bound = len(data) if limit is None else min(limit, len(data))
    table = segment.file_offset + segment.length
    if table + 2 > bound:
        raise NeParseError(f"segment {segment.index} has a truncated fixup count")
    count = _u16(data, table)
    table_start = table + 2
    table_end = table_start + count * RELOCATION_RECORD_SIZE
    if table_end > bound:
        raise NeParseError(f"segment {segment.index} has a truncated fixup block")
    fixups: dict[int, NeFixup] = {}
    for source, flags, location, target1, target2 in _FIXUP_ENTRY.iter_unpack(
        memoryview(data)[table_start:table_end]
    ):
        fixup = NeFixup(source & 0x0F, flags, target1, target2, bool(flags & ADDITIVE_FLAG))
        if fixup.additive:
            addend_size = 1 if fixup.source == SOURCE_LOW_BYTE else 2
            if location + addend_size <= len(raw):
                fixups[location] = fixup
            continue
        for site in walk_fixup_chain(raw, location):
            if site in fixups:
                break
            fixups[site] = fixup
    return fixups


def load_ne_image(path: Path) -> NeImage:
    """Open and parse an NE executable from `path`."""
    return NeImage(path)


def ne_relocations():
    """Return `(TARGET_MASK, read_segment_fixups, walk_fixup_chain)`."""
    return TARGET_MASK, read_segment_fixups, walk_fixup_chain


def logical_segment_bytes(image: NeImage, index: int) -> bytes:
    """Expand NE iterated segment records for address-based reads without mutating `image`."""
    stored = image.seg_bytes(index)
    if not image.segment_records[index].is_iterated:
        return stored
    expanded = bytearray()
    cursor = 0
    while cursor < len(stored):
        if cursor + 4 > len(stored):
            raise NeParseError(f"segment {index + 1}: truncated iteration header")
        count, size = struct.unpack_from("<HH", stored, cursor)
        cursor += 4
        if not count or not size or cursor + size > len(stored):
            raise NeParseError(f"segment {index + 1}: invalid iteration payload")
        if len(expanded) + count * size > NE_SEGMENT_CAPACITY:
            raise NeParseError(f"segment {index + 1}: iterated data exceeds 64 KiB")
        expanded.extend(stored[cursor : cursor + size] * count)
        cursor += size
    return bytes(expanded)
