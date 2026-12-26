"""Project configuration and root discovery for pas2bcc."""

from __future__ import annotations

import os
import tomllib
from dataclasses import dataclass, field
from pathlib import Path

ROOT_MARKERS = ("pas2bcc.toml", "rebrew-project.toml")

DEFAULT_BORLAND_IMAGE = "fx8-d2-fixed/borland:3.1-decompme-win16"
DEFAULT_WATCOM_IMAGE = "fx9-v1196/watcom:2.0-win16"
DEFAULT_DELPHI_IMAGE = "192.168.0.100:5000/rebrew/delphi:1.0-win16"
DEFAULT_BORLAND_FLAGS = ("-ml", "-p", "-2", "-O-", "-r-", "-w-par")
DEFAULT_SKIP_DIRS = frozenset({
    ".git", ".scratch", ".venv", "build", "output", "dist", "bin", ".rebrew", ".pytest_cache",
})
DEFAULT_EXCLUDED_UNITS = frozenset({"DATAVAL", "SPANDATA"})
DEFAULT_TARGETS: dict[str, tuple[str, str]] = {
    "main": ("measurement", "HOLIDAY.EXE"),
    "english": ("english_measurement", "HOLIDAYE.EXE"),
}
DEFAULT_EDITIONS: dict[str, tuple[str, str, tuple[str, ...]]] = {
    "english": ("original/holiday_en.exe", "bin/english/HOLIDAY.MAP", ("ENGLISH", "SPLICE")),
}


def find_root(start: Path | None = None) -> Path | None:
    """Locate the project root via `PAS2BCC_ROOT` or a `pas2bcc.toml` / `rebrew-project.toml` marker."""
    env = os.environ.get("PAS2BCC_ROOT")
    if env:
        return Path(env).resolve()
    candidates = [start.resolve()] if start is not None else [Path.cwd().resolve(), Path(__file__).resolve()]
    for base in candidates:
        for parent in (base, *base.parents):
            if any((parent / marker).is_file() for marker in ROOT_MARKERS):
                return parent
    return None


@dataclass(frozen=True)
class ProjectConfig:
    """Paths, tool images, and edition settings for a pas2bcc consumer project."""

    root: Path | None = None
    c_root: Path = Path("src/c")
    c_include: Path = Path("src/c/include")
    pas_root: Path = Path("src/main")
    data_root: Path = Path("src/data")
    work_dir: Path = Path("build/c")
    stage_dir: Path = Path(".scratch/c-build")
    cache_dir: Path = Path(".scratch/convert/listings")
    convert_dir: Path = Path(".scratch/convert")
    oracle_cache: Path = Path(".scratch/oracle/oracle.json")
    oracle_work: Path = Path(".scratch/oracle")
    symbols_path: Path = Path("build/c/symbols.txt")
    original_exe: Path = Path("original/holiday.exe")
    status_file: Path = Path("status.json")
    build_script: Path = Path("build.sh")
    entry_dpr: str | None = "HOLIDAY.DPR"
    targets: dict[str, tuple[str, str]] = field(default_factory=lambda: dict(DEFAULT_TARGETS))
    editions: dict[str, tuple[str, str, tuple[str, ...]]] = field(default_factory=lambda: dict(DEFAULT_EDITIONS))
    skip_dirs: frozenset[str] = DEFAULT_SKIP_DIRS
    excluded_units: frozenset[str] = DEFAULT_EXCLUDED_UNITS
    borland_image: str = DEFAULT_BORLAND_IMAGE
    watcom_image: str = DEFAULT_WATCOM_IMAGE
    delphi_image: str = DEFAULT_DELPHI_IMAGE
    borland_flags: tuple[str, ...] = DEFAULT_BORLAND_FLAGS
    compilers: int = 8

    def resolve(self, path: Path | str) -> Path:
        """Resolve a config path relative to `root` when `root` is known."""
        p = Path(path)
        if p.is_absolute() or self.root is None:
            return p
        return self.root / p

    def require_root(self) -> Path:
        """Return `root`, raising `SystemExit` with setup instructions if unset."""
        if self.root is not None:
            return self.root
        raise SystemExit(
            "Project root not found (create pas2bcc.toml or rebrew-project.toml, "
            f"or set PAS2BCC_ROOT) above {Path.cwd()}"
        )


def _read_toml_section(root: Path | None) -> dict[str, object]:
    if root is None:
        return {}
    cfg_file = root / "pas2bcc.toml"
    if not cfg_file.is_file():
        return {}
    data = tomllib.loads(cfg_file.read_text(encoding="utf-8"))
    if isinstance(data.get("tool"), dict) and isinstance(data["tool"].get("pas2bcc"), dict):
        return data["tool"]["pas2bcc"]
    return data


def _as_path(raw: dict[str, object], key: str, default: Path, root: Path | None) -> Path:
    value = raw.get(key, default)
    p = Path(str(value))
    return p if p.is_absolute() or root is None else root / p


def _as_targets(raw: object) -> dict[str, tuple[str, str]]:
    if raw is None:
        return dict(DEFAULT_TARGETS)
    if not isinstance(raw, dict):
        raise ValueError(f"targets must be a mapping, got {type(raw).__name__}")
    out: dict[str, tuple[str, str]] = {}
    for name, spec in raw.items():
        if isinstance(spec, dict) and "status_key" in spec and "exe" in spec:
            out[str(name)] = (str(spec["status_key"]), str(spec["exe"]))
        elif isinstance(spec, (list, tuple)) and len(spec) == 2:
            out[str(name)] = (str(spec[0]), str(spec[1]))
        else:
            raise ValueError(f"invalid target spec for {name!r}: {spec!r}")
    return out


def _as_editions(raw: object) -> dict[str, tuple[str, str, tuple[str, ...]]]:
    if raw is None:
        return dict(DEFAULT_EDITIONS)
    if not isinstance(raw, dict):
        raise ValueError(f"editions must be a mapping, got {type(raw).__name__}")
    out: dict[str, tuple[str, str, tuple[str, ...]]] = {}
    for name, spec in raw.items():
        if isinstance(spec, dict) and "exe" in spec and "map_file" in spec:
            defs = spec.get("defines", ())
            if not isinstance(defs, (list, tuple)):
                raise ValueError(f"edition {name!r} defines must be a list, got {type(defs).__name__}")
            out[str(name)] = (str(spec["exe"]), str(spec["map_file"]), tuple(str(d) for d in defs))
        elif isinstance(spec, (list, tuple)) and len(spec) == 3:
            if not isinstance(spec[2], (list, tuple)):
                raise ValueError(f"edition {name!r} defines must be a list, got {type(spec[2]).__name__}")
            out[str(name)] = (str(spec[0]), str(spec[1]), tuple(str(d) for d in spec[2]))
        else:
            raise ValueError(f"invalid edition spec for {name!r}: {spec!r}")
    return out


def load_config(root: Path | None = None) -> ProjectConfig:
    """Load `ProjectConfig` from `root` (or auto-discovered root), optional `pas2bcc.toml`, and env vars."""
    resolved_root = root.resolve() if root is not None else find_root()
    raw = _read_toml_section(resolved_root)

    c_root = _as_path(raw, "c_root", Path("src/c"), resolved_root)
    c_include = _as_path(raw, "c_include", c_root / "include", resolved_root)
    pas_root = _as_path(raw, "pas_root", Path("src/main"), resolved_root)
    data_root = _as_path(raw, "data_root", Path("src/data"), resolved_root)
    work_dir = _as_path(raw, "work_dir", Path("build/c"), resolved_root)
    stage_dir = _as_path(raw, "stage_dir", Path(".scratch/c-build"), resolved_root)
    convert_dir = _as_path(raw, "convert_dir", Path(".scratch/convert"), resolved_root)
    cache_dir = _as_path(raw, "cache_dir", convert_dir / "listings", resolved_root)
    oracle_work = _as_path(raw, "oracle_work", Path(".scratch/oracle"), resolved_root)
    oracle_cache = _as_path(raw, "oracle_cache", oracle_work / "oracle.json", resolved_root)
    symbols_path = _as_path(raw, "symbols_path", work_dir / "symbols.txt", resolved_root)
    original_env = os.environ.get("PAS2BCC_ORIGINAL_EXE")
    if original_env:
        p = Path(original_env)
        original_exe = p if p.is_absolute() or resolved_root is None else resolved_root / p
    else:
        original_exe = _as_path(raw, "original_exe", Path("original/holiday.exe"), resolved_root)
    status_file = _as_path(raw, "status_file", Path("status.json"), resolved_root)
    build_script = _as_path(raw, "build_script", Path("build.sh"), resolved_root)

    entry_raw = raw.get("entry_dpr", "HOLIDAY.DPR")
    entry_dpr = None if entry_raw in (None, "") else str(entry_raw)

    skip_raw = raw.get("skip_dirs")
    skip_dirs = (
        frozenset(str(x) for x in skip_raw)
        if isinstance(skip_raw, (list, tuple, set))
        else DEFAULT_SKIP_DIRS
    )
    excluded_raw = raw.get("excluded_units")
    excluded_units = (
        frozenset(str(x).upper() for x in excluded_raw)
        if isinstance(excluded_raw, (list, tuple, set))
        else DEFAULT_EXCLUDED_UNITS
    )
    flags_raw = raw.get("borland_flags")
    borland_flags = (
        tuple(str(x) for x in flags_raw)
        if isinstance(flags_raw, (list, tuple))
        else DEFAULT_BORLAND_FLAGS
    )

    borland_image = os.environ.get("PAS2BCC_BORLAND_IMAGE") or str(raw.get("borland_image", DEFAULT_BORLAND_IMAGE))
    watcom_image = os.environ.get("PAS2BCC_WATCOM_IMAGE") or str(raw.get("watcom_image", DEFAULT_WATCOM_IMAGE))
    delphi_image = os.environ.get("PAS2BCC_DELPHI_IMAGE") or str(raw.get("delphi_image", DEFAULT_DELPHI_IMAGE))
    comp_raw = raw.get("compilers", 8)
    if isinstance(comp_raw, bool) or not isinstance(comp_raw, (int, str)):
        raise ValueError(f"invalid compilers value: {comp_raw!r}")
    compilers = int(comp_raw)
    if compilers < 1:
        raise ValueError(f"compilers must be >= 1, got {compilers}")

    return ProjectConfig(
        root=resolved_root,
        c_root=c_root,
        c_include=c_include,
        pas_root=pas_root,
        data_root=data_root,
        work_dir=work_dir,
        stage_dir=stage_dir,
        cache_dir=cache_dir,
        convert_dir=convert_dir,
        oracle_cache=oracle_cache,
        oracle_work=oracle_work,
        symbols_path=symbols_path,
        original_exe=original_exe,
        status_file=status_file,
        build_script=build_script,
        entry_dpr=entry_dpr,
        targets=_as_targets(raw.get("targets")),
        editions=_as_editions(raw.get("editions")),
        skip_dirs=skip_dirs,
        excluded_units=excluded_units,
        borland_image=borland_image,
        watcom_image=watcom_image,
        delphi_image=delphi_image,
        borland_flags=borland_flags,
        compilers=compilers,
    )
