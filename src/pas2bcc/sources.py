"""Where the C lives: src/c/<area>/<name>.c, each naming its Pascal unit on its first line (`/* ANIM.PAS: ... */`)."""

import os
import re
from pathlib import Path


def find_root(start: Path | None = None) -> Path | None:
    """Locate the project root containing `rebrew-project.toml` (or `PAS2BCC_ROOT`)."""
    env = os.environ.get("PAS2BCC_ROOT")
    if env:
        return Path(env).resolve()
    candidates = [start] if start is not None else [Path.cwd(), Path(__file__).resolve()]
    for base in candidates:
        for parent in (base, *base.parents):
            if (parent / "rebrew-project.toml").is_file():
                return parent
    return None


ROOT = find_root()
C_ROOT = (ROOT / "src" / "c") if ROOT is not None else Path("src/c")
C_INCLUDE = C_ROOT / "include"  # headers shared by every unit; a unit's own header sits beside its .c
UNIT_MARKER = re.compile(r"/\* (\w+)\.PAS: ")


def unit_of(source: Path) -> str:
    """The Pascal unit (upper case) whose routines source holds."""
    with source.open(encoding="latin-1") as f:
        m = UNIT_MARKER.match(f.readline())
    if not m:
        raise SystemExit(f"{source}: first line must name its Pascal unit, as `/* ANIM.PAS: ... */`")
    return m.group(1).upper()


def c_sources(c_root: Path | None = None) -> dict[str, Path]:
    """Pascal unit -> C file, in unit order."""
    root = C_ROOT if c_root is None else c_root
    found: dict[str, Path] = {}
    for source in sorted(root.glob("*/*.c")):
        unit = unit_of(source)
        if unit in found:
            raise SystemExit(f"{source} and {found[unit]} both hold {unit}.PAS")
        found[unit] = source
    return dict(sorted(found.items()))
