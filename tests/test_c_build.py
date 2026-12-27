"""Tests for `pas2bcc.c_build` orchestration and `pas2bcc.convert` helpers."""

from __future__ import annotations

import struct
import subprocess
from pathlib import Path

import pytest

from pas2bcc import c_build, convert
from pas2bcc.config import ProjectConfig
from pas2bcc.ne import SEGMENT_HAS_RELOCATIONS, SOURCE_SELECTOR, TARGET_INTERNAL


def _omf_record(kind: int, body: bytes) -> bytes:
    return bytes([kind]) + struct.pack("<H", len(body) + 1) + body + b"\0"


def _omf_name(text: str) -> bytes:
    return bytes([len(text)]) + text.encode("ascii")


def _minimal_ne(seg_bytes: bytes) -> bytes:
    mz = bytearray(0x40)
    mz[0:2] = b"MZ"
    struct.pack_into("<I", mz, 0x3C, 0x40)
    ne = bytearray(0x40)
    ne[0:2] = b"NE"
    struct.pack_into("<H", ne, 0x1C, 1)
    struct.pack_into("<H", ne, 0x22, 0x40)
    struct.pack_into("<H", ne, 0x32, 4)
    # Segment starts at offset 0x90 (sector 9)
    seg_table = struct.pack("<HHHH", 9, len(seg_bytes), SEGMENT_HAS_RELOCATIONS, len(seg_bytes))
    pad = bytes(0x90 - (0x40 + 0x40 + len(seg_table)))
    relocs = struct.pack("<HBBHHH", 1, SOURCE_SELECTOR, TARGET_INTERNAL, 2, 1, 0)
    return bytes(mz + ne + seg_table + pad + seg_bytes + relocs)


def test_splice_preserves_relocated_bytes_and_rejects_segment_overflow(tmp_path: Path) -> None:
    exe = tmp_path / "app.exe"
    exe.write_bytes(_minimal_ne(bytes([0x11, 0x22, 0xAA, 0xBB, 0x55, 0x66])))
    # Routine at 0x00000001 overwrites offsets 1, 4, 5 while keeping relocated offsets 2..3 intact
    c_build.splice(exe, [(0x00000001, bytes([0x90, 0x00, 0x00, 0xCC, 0xCB, 0x00]), {1, 2})])
    raw = exe.read_bytes()
    assert raw[0x90:0x96] == bytes([0x11, 0x90, 0xAA, 0xBB, 0xCC, 0xCB])

    # Non-zero trailing byte past stored segment length must fail loudly
    with pytest.raises(SystemExit, match="run past segment end"):
        c_build.splice(exe, [(0x00000004, bytes([0x90, 0x90, 0x01]), set())])


def test_compile_unit_caches_asm_obj_refusals_and_widens(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    src_dir = tmp_path / "src"
    inc_dir = src_dir / "include"
    inc_dir.mkdir(parents=True)
    (inc_dir / "types.h").write_text("typedef unsigned char uint8_t;\n")
    src = src_dir / "demo.c"
    long_ident = "VeryLongIdentifierNameExceeding32Chars"
    src.write_text(f'#include "types.h"\nvoid {long_ident}(void) {{}}\n')
    work = tmp_path / "work"
    work.mkdir()
    cache = tmp_path / "cache"
    cfg = ProjectConfig(root=tmp_path, c_root=src_dir, c_include=inc_dir)

    omf = (
        _omf_record(0x90, b"\0\x01" + _omf_name("F") + b"\0\0\0")
        + _omf_record(0xA0, b"\x01\0\0\xCB")
    )
    calls: list[list[str]] = []
    widen_rounds = {"count": 0}

    def fake_run(argv, *, capture_output=True, text=True, check=False):
        cmd = list(argv)
        calls.append(cmd)
        if cmd[0] == "docker" and "/bcc-asm.sh" in cmd:
            (work / "demo.asm").write_text("F\tproc\tfar\n\tret\t\nF\tendp\n")
        elif "asmopt.py" in cmd[1]:
            (work / "demo-opt.asm").write_text("F\tproc\tfar\n\tret\t\nF\tendp\n")
        elif cmd[0] == "docker" and "wasm" in cmd:
            (work / "demo-w.obj").write_bytes(omf)
        elif "delphify.py" in cmd[1]:
            (work / "demo.obj").write_bytes(omf)
        return subprocess.CompletedProcess(cmd, 0, "", "")

    def fake_widen(listing_text: str, routines: dict[str, bytes]) -> str | None:
        widen_rounds["count"] += 1
        return listing_text + "\n" if widen_rounds["count"] == 1 else None

    monkeypatch.setattr(c_build.subprocess, "run", fake_run)
    monkeypatch.setattr(c_build, "widen", fake_widen)

    out = c_build.compile_unit(tmp_path, src, "demo", work, cache=cache, config=cfg)
    assert out == work / "demo.obj"
    assert out.read_bytes() == omf
    # 32-char Borland identifier truncation applied to lowered C
    assert long_ident[:32] in (work / "demo.c").read_text(encoding="latin-1")
    assert long_ident not in (work / "demo.c").read_text(encoding="latin-1")
    # wasm ran twice because widen() lengthened once then converged
    assert sum(1 for c in calls if c[0] == "docker" and "wasm" in c) == 2

    # Second run hits both .asm and .obj cache with zero subprocesses
    calls.clear()
    out2 = c_build.compile_unit(tmp_path, src, "demo", work, cache=cache, config=cfg)
    assert out2 == work / "demo.obj"
    assert calls == []

    # Compiler error gets cached as .log and replayed without re-invoking Docker
    bad = src_dir / "bad.c"
    bad.write_text("void Broken(void) { @ }\n")

    def failing_run(argv, *, capture_output=True, text=True, check=False):
        calls.append(list(argv))
        return subprocess.CompletedProcess(list(argv), 1, "", "Error bad.c 1: Illegal character '@'\n")

    monkeypatch.setattr(c_build.subprocess, "run", failing_run)
    with pytest.raises(SystemExit, match="Illegal character"):
        c_build.compile_unit(tmp_path, bad, "bad", work, cache=cache, config=cfg)
    assert len(calls) == 1
    with pytest.raises(SystemExit, match="Illegal character"):
        c_build.compile_unit(tmp_path, bad, "bad", work, cache=cache, config=cfg)
    assert len(calls) == 1  # replayed from cached .log


def test_convert_helpers_choice_vectors_code_length_and_mnemonics() -> None:
    alike, others = convert.choice_vectors([(2, "index"), (2, "index"), (2, "cmp")])
    assert alike == [(0, 0, 0), (0, 0, 1), (1, 1, 0), (1, 1, 1)]
    assert len(alike) + len(others) == 8
    assert not (set(alike) & set(others))

    # Above MAX_VARIANTS, `others` falls back to single-point mutations
    many_alike, many_others = convert.choice_vectors([(2, "k")] * 8)
    assert many_alike == [(0,) * 8, (1,) * 8]
    assert len(many_others) == 8

    # code_length stops at the first ret/retf and mnemonics strips jump targets/addresses
    # nop (90); jmp +2 (EB 02); retf (CB); nop (90)
    code = bytes([0x90, 0xEB, 0x02, 0xCB, 0x90])
    assert convert.code_length(code) == 4
    mnems = convert.mnemonics(code)
    assert mnems[:3] == ["nop", "jmp", "retf"]
