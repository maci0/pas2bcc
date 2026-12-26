"""Where the C lives: `<c_root>/<area>/<name>.c`, each naming its Pascal unit on line 1 (`/* ANIM.PAS: ... */`)."""

import re
from pathlib import Path

from pas2bcc.config import find_root, load_config

ROOT = find_root()
C_ROOT = (ROOT / "src" / "c") if ROOT is not None else Path("src/c")
C_INCLUDE = C_ROOT / "include"  # headers shared by every unit; a unit's own header sits beside its .c
UNIT_MARKER = re.compile(r"/\* (\w+)\.PAS: ")

__all__ = ["C_INCLUDE", "C_ROOT", "ROOT", "UNIT_MARKER", "c_sources", "find_root", "unit_of"]


def unit_of(source: Path) -> str:
    """The Pascal unit (upper case) whose routines source holds."""
    with source.open(encoding="latin-1") as f:
        m = UNIT_MARKER.match(f.readline())
    if not m:
        raise SystemExit(f"{source}: first line must name its Pascal unit, as `/* ANIM.PAS: ... */`")
    return m.group(1).upper()


def c_sources(c_root: Path | None = None) -> dict[str, Path]:
    """Pascal unit -> C file, in unit order."""
    if c_root is None:
        root = C_ROOT if ROOT is not None or C_ROOT != Path("src/c") else load_config().c_root
    else:
        root = c_root
    found: dict[str, Path] = {}
    for source in sorted(root.glob("*/*.c")):
        unit = unit_of(source)
        if unit in found:
            raise SystemExit(f"{source} and {found[unit]} both hold {unit}.PAS")
        found[unit] = source
    return dict(sorted(found.items()))
