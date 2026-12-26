"""Tests for project configuration discovery, loading, and optional NE helpers."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path

import pytest

from pas2bcc.config import find_root, load_config
from pas2bcc.ne import logical_segment_bytes
from pas2bcc.sema import Program


def test_find_root_prefers_env_var(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("PAS2BCC_ROOT", str(tmp_path))
    assert find_root() == tmp_path.resolve()


@pytest.mark.parametrize("marker", ["pas2bcc.toml", "rebrew-project.toml"])
def test_find_root_walks_up_for_markers(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, marker: str) -> None:
    monkeypatch.delenv("PAS2BCC_ROOT", raising=False)
    (tmp_path / marker).write_text("", encoding="utf-8")
    nested = tmp_path / "a" / "b"
    nested.mkdir(parents=True)
    assert find_root(nested) == tmp_path


def test_load_config_reads_pas2bcc_toml(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.delenv("PAS2BCC_ORIGINAL_EXE", raising=False)
    monkeypatch.delenv("PAS2BCC_BORLAND_IMAGE", raising=False)
    (tmp_path / "pas2bcc.toml").write_text(
        """
c_root = "c_src"
pas_root = "pas_src"
original_exe = "orig/app.exe"
entry_dpr = "APP.DPR"
excluded_units = ["scratch"]
compilers = 4

[targets.main]
status_key = "app"
exe = "APP.EXE"

[editions.fr]
exe = "orig/app_fr.exe"
map_file = "bin/fr/APP.MAP"
defines = ["FRENCH", "SPLICE"]
""",
        encoding="utf-8",
    )
    cfg = load_config(tmp_path)
    assert cfg.root == tmp_path.resolve()
    assert cfg.c_root == tmp_path.resolve() / "c_src"
    assert cfg.pas_root == tmp_path.resolve() / "pas_src"
    assert cfg.original_exe == tmp_path.resolve() / "orig" / "app.exe"
    assert cfg.entry_dpr == "APP.DPR"
    assert cfg.excluded_units == frozenset({"SCRATCH"})
    assert cfg.compilers == 4
    assert cfg.targets == {"main": ("app", "APP.EXE")}
    assert cfg.editions == {"fr": ("orig/app_fr.exe", "bin/fr/APP.MAP", ("FRENCH", "SPLICE"))}


def test_logical_segment_bytes_expands_iterated_records() -> None:
    @dataclass
    class _Seg:
        is_iterated: bool

    class _Img:
        def __init__(self, raw: bytes, iterated: bool) -> None:
            self._raw = raw
            self.segment_records = [_Seg(iterated)]

        def seg_bytes(self, index: int) -> bytes:
            assert index == 0
            return self._raw

    plain = _Img(b"\x90\xc3", False)
    assert logical_segment_bytes(plain, 0) == b"\x90\xc3"

    iterated = _Img(b"\x03\x00\x02\x00AB\x02\x00\x01\x00Z", True)
    assert logical_segment_bytes(iterated, 0) == b"ABABABZZ"

    truncated = _Img(b"\x01\x00", True)
    with pytest.raises(ValueError, match="truncated"):
        logical_segment_bytes(truncated, 0)


def test_program_respects_entry_dpr(tmp_path: Path) -> None:
    (tmp_path / "USED.PAS").write_text("unit Used;\ninterface\nimplementation\nend.\n", encoding="latin-1")
    (tmp_path / "SKIP.PAS").write_text("unit Skip;\ninterface\nimplementation\nend.\n", encoding="latin-1")
    (tmp_path / "APP.DPR").write_text("program App;\nuses Used;\nbegin end.\n", encoding="latin-1")
    prog = Program(tmp_path)
    assert list(prog.units) == ["used"]
    prog_explicit = Program(tmp_path, entry_dpr="APP.DPR")
    assert list(prog_explicit.units) == ["used"]


def test_load_config_env_precedence_derived_paths_and_validation(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    (tmp_path / "pas2bcc.toml").write_text(
        'c_root = "custom_c"\nwork_dir = "custom_work"\noriginal_exe = "from_toml.exe"\n',
        encoding="utf-8",
    )
    monkeypatch.setenv("PAS2BCC_ORIGINAL_EXE", "from_env.exe")
    cfg = load_config(tmp_path)
    assert cfg.c_include == tmp_path.resolve() / "custom_c" / "include"
    assert cfg.symbols_path == tmp_path.resolve() / "custom_work" / "symbols.txt"
    assert cfg.original_exe == tmp_path.resolve() / "from_env.exe"

    (tmp_path / "pas2bcc.toml").write_text("compilers = 0\n", encoding="utf-8")
    with pytest.raises(ValueError, match="compilers"):
        load_config(tmp_path)
