"""Lazy wrappers around optional `rebrew` NE binary helpers."""

from __future__ import annotations

import struct
from pathlib import Path
from typing import Any

NE_SEGMENT_CAPACITY = 0x10000
_INSTALL_HINT = "NE binary analysis requires optional dependency 'rebrew' (pip install 'pas2bcc[rebrew]')."


def load_ne_image(path: Path) -> Any:
    """Open an NE executable via `rebrew.formats.ne_analysis.NeImage`."""
    try:
        from rebrew.formats.ne_analysis import NeImage
    except ImportError as exc:
        raise ImportError(_INSTALL_HINT) from exc
    return NeImage(path)


def ne_relocations() -> tuple[int, Any, Any]:
    """Return `(TARGET_MASK, read_segment_fixups, walk_fixup_chain)` from `rebrew`."""
    try:
        from rebrew.formats.ne_relocations import TARGET_MASK, read_segment_fixups, walk_fixup_chain
    except ImportError as exc:
        raise ImportError(_INSTALL_HINT) from exc
    return TARGET_MASK, read_segment_fixups, walk_fixup_chain


def logical_segment_bytes(image: Any, index: int) -> bytes:
    """Expand NE iterated segment records for address-based reads without mutating `image`."""
    stored: bytes = image.seg_bytes(index)
    if not image.segment_records[index].is_iterated:
        return stored
    expanded = bytearray()
    cursor = 0
    while cursor < len(stored):
        if cursor + 4 > len(stored):
            raise ValueError(f"segment {index + 1}: truncated iteration header")
        count, size = struct.unpack_from("<HH", stored, cursor)
        cursor += 4
        if not count or not size or cursor + size > len(stored):
            raise ValueError(f"segment {index + 1}: invalid iteration payload")
        if len(expanded) + count * size > NE_SEGMENT_CAPACITY:
            raise ValueError(f"segment {index + 1}: iterated data exceeds 64 KiB")
        expanded.extend(stored[cursor:cursor + size] * count)
        cursor += size
    return bytes(expanded)
