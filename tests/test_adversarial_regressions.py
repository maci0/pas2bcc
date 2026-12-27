"""Regression tests for bugs found during the full-codebase adversarial review."""

from __future__ import annotations

from pathlib import Path
from types import SimpleNamespace

import pytest

from pas2bcc import asmopt, cases, config, delphify, editions, filler, link, locals as locals_mod, loops, omf, operands, oracle, reach, results, sema, stores
from pas2bcc.pascal import ParseError, Routine, lex, parse, routines
from pas2bcc.sema import Program
from pas2bcc.translate import Output, Translator


def _tr(tmp_path: Path, src: str, routine_name: str, unit: str = "demo") -> tuple[str, Output]:
    (tmp_path / f"{unit.upper()}.PAS").write_text(src, encoding="latin-1")
    prog = Program(tmp_path)
    r = next(d for d in prog.units[unit].implementation if isinstance(d, Routine) and d.header.name == routine_name)
    out = Output()
    tr = Translator(prog, unit, r, out, lambda _s: True)
    return tr.translate(), out


# ---- pascal.py

def test_pascal_nested_ifdef_else_and_include_cycle(tmp_path: Path) -> None:
    toks = lex("{$IFDEF A} x {$ELSE} {$IFDEF B} y {$ELSE} z {$ENDIF} {$ENDIF}")
    assert [t.text for t in toks[:-1]] == ["z"]
    toks_a = lex("{$IFDEF A} x {$ELSE} {$IFDEF B} y {$ELSE} z {$ENDIF} {$ENDIF}", frozenset({"A"}))
    assert [t.text for t in toks_a[:-1]] == ["x"]

    (tmp_path / "A.INC").write_text("{$I B.INC}\n", encoding="latin-1")
    (tmp_path / "B.INC").write_text("{$I A.INC}\n", encoding="latin-1")
    with pytest.raises(ParseError, match="cyclic include"):
        lex("{$I A.INC}", directory=tmp_path)


def test_pascal_array_of_const_out_param_subrange_and_double_at() -> None:
    u = parse("""unit Demo;
interface
type TRange = (1 + 2)..10;
procedure Foo(const Args: array of const; Out: Integer);
implementation
procedure Foo(const Args: array of const; Out: Integer);
var P: Pointer;
begin
  P := @@Out;
end;
end.
""")
    r = routines(u)[0]
    assert [p.names for p in r.header.params] == [["Args"], ["Out"]]
    with pytest.raises(ParseError, match="unterminated"):
        lex("(* never closed")
    with pytest.raises(ParseError):
        parse("unit X; interface implementation procedure P; var I: Integer; begin for I := 1 do ; end; end.")


# ---- sema.py

def test_sema_local_shadowing_subrange_sizes_and_folding(tmp_path: Path) -> None:
    (tmp_path / "DEMO.PAS").write_text("""unit Demo;
interface
type
  TSignedByte = -128..127;
  TSignedWord = -129..127;
  TNegZero = -10..0;
  TZeroOnly = 0..0;
const
  DivNeg = -7 div 2;
  ModNeg = -7 mod 2;
  ShrNeg = (-1) shr 1;
var
  G: LongInt;
procedure Shadow;
implementation
procedure Shadow;
var G: Byte;
begin
  G := 1;
end;
end.
""", encoding="latin-1")
    prog = Program(tmp_path)
    assert prog.scopes["demo"]["tsignedbyte"].type.size == 1
    assert prog.scopes["demo"]["tsignedword"].type.size == 2
    assert prog.scopes["demo"]["tnegzero"].type.is_subrange
    assert prog.scopes["demo"]["tzeroonly"].type.is_subrange
    assert prog.fold("demo", ("name", "DivNeg"), prog.scopes["demo"]) == -3
    assert prog.fold("demo", ("name", "ModNeg"), prog.scopes["demo"]) == -1
    assert prog.fold("demo", ("name", "ShrNeg"), prog.scopes["demo"]) == 0x7FFFFFFF
    r = routines(prog.units["demo"])[0]
    sc = sema.routine_scope(prog, "demo", r)
    assert sc["g"].type.size == 1
    assert prog.scopes["demo"]["g"].type.size == 4  # outer global Symbol not mutated


# ---- oracle.py

def test_oracle_infra_failure_does_not_poison_cache(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    cache = tmp_path / "oracle.json"
    orc = oracle.Oracle(cache, tmp_path / "work")
    monkeypatch.setattr(oracle.subprocess, "run", lambda *a, **kw: SimpleNamespace(returncode=125, stdout="", stderr="docker down"))
    with pytest.raises(RuntimeError, match="DCC probe"):
        orc.ask([("const", "FOO")])
    assert not cache.exists()
    assert orc.get(("const", "FOO")) is None


# ---- translate.py

def test_translate_user_temp_var_and_var_array_param(tmp_path: Path) -> None:
    src = """unit Demo;
interface
type TArr = array[0..3] of Integer;
procedure P(var A: TArr; var TempPath: string);
implementation
procedure P(var A: TArr; var TempPath: string);
var OutS: string;
begin
  OutS := TempPath + 'a' + 'b';
  A[0] := 1;
end;
end.
"""
    text, _ = _tr(tmp_path, src, "P")
    assert "int (*A)[4]" in text
    assert "PStrLoad(Temp1, TempPath);" in text
    assert 'PStrCat(Temp1, CODE_TEXT("a"));' in text


def test_translate_intrinsics_control_flow_and_edge_cases(tmp_path: Path) -> None:
    src = """unit Demo;
interface
type
  TMethod = procedure of object;
  TBox = class
    constructor Create;
  end;
procedure Run(Ev: TMethod; P: PChar; OpenA: array of Integer; Flag, B: Boolean; X: Integer);
procedure CallOpen;
implementation
constructor TBox.Create;
begin
  Exit;
end;
procedure Run(Ev: TMethod; P: PChar; OpenA: array of Integer; Flag, B: Boolean; X: Integer);
var
  S: string;
  Pt: TPoint;
  L: LongInt;
begin
  S := ChangeFileExt('a.txt', '.bak');
  S := FormatDateTime('yyyy', 1.0);
  S := StrPas(P);
  Pt := Point(1, 2);
  L := Low(LongInt);
  if Assigned(Ev) then WriteLn(X);
  if Flag then
  begin
    if B then X := 1;
  end
  else
    X := 2;
  while Flag do
    case X and $FF of
      1: Break;
    end;
  repeat
    if Flag then Continue;
  until S + 'x' = 'yx';
end;
procedure CallOpen;
var
  Fixed: array[0..2] of Integer;
  Ev: TMethod;
begin
  Run(Ev, nil, Fixed, True, False, 0);
end;
end.
"""
    ctor, _ = _tr(tmp_path, src, "TBox.Create")
    assert "return Self;" in ctor

    run_c, out = _tr(tmp_path, src, "Run")
    assert "ChangeFileExt(Temp" in run_c
    assert "FormatDateTime(Temp" in run_c
    assert "StrPas(Temp" in run_c and "char *S" in out.externs["StrPas"]
    assert "extern struct TPoint Point();" in out.externs["Point"]
    assert "(Ev.Code != 0)" in run_c
    assert "extern void WriteLn();" in out.externs["WriteLn"]
    assert "if (Flag) { if (B) X = 1; } else X = 2;" in run_c
    assert "goto out" in run_c and "out1: ;" in run_c
    assert "goto cont" in run_c and "cont2: ;" in run_c

    call_c, _ = _tr(tmp_path, src, "CallOpen")
    assert "Fixed, 2," in call_c


# ---- C lowering passes

def test_lowering_passes_preserve_literals_and_control_flow() -> None:
    # stores.py: char literal RHS must not be eaten by trailing whitespace regex
    st_src = "uint8_t A[8];\nvoid F(int I) { A[I] = 'x'; }\n"
    st_out = stores.spell_stores(st_src)
    assert "'x'" in st_out

    # operands.py: char literal operand not stripped into lead/tail
    op_src = "uint8_t A[8];\nint F(int I) { return 'x' + A[I]; }\n"
    assert "'x'" in operands.spell_operands(op_src)

    # cases.py: constant() rejects bool, div-by-zero, recursive macro; edition() handles #if !defined(ENGLISH)
    with pytest.raises(ValueError):
        cases.constant("True", {})
    with pytest.raises(ValueError):
        cases.constant("1 / 0", {})
    with pytest.raises(ValueError):
        cases.constant("A", {"A": "B", "B": "A"})
    ed_src = "#if !defined(ENGLISH)\nint DE;\n#endif\n"
    assert "int DE;" not in cases.edition(ed_src, ("ENGLISH",))
    assert "int DE;" in cases.edition(ed_src, ())

    # loops.py: skip counted loop with unnested continue, and keep guard on empty literal range
    cont_loop = "for (I = 0; I <= 5; I++) { if (A) continue; F(I); }"
    assert loops.spell_out(cont_loop) == cont_loop
    empty_loop = "for (I = 5; I <= 3; I++) { F(I); }"
    assert "if (I <= 3)" in loops.spell_out(empty_loop)

    # results.py: return inside loop must jump to leave, not fall through loop
    res_src = "int F(int N)\n{\n    while (N--) { return N; }\n}\n"
    res_out = results.spell_results(res_src)
    assert "goto leave;" in res_out and "leave: return Result;" in res_out

    # locals.py: skip routine with param named L, and do not rewrite goto labels
    has_l = "void F(int L)\n{\n    int X;\n    X = L;\n}\n"
    assert locals_mod.spell_locals(has_l) == has_l
    has_lbl = "void F(void)\n{\n    int X;\n    goto X;\nX:\n    X = 1;\n}\n"
    loc_out = locals_mod.spell_locals(has_lbl)
    assert "goto X;" in loc_out and "\nX:\n" in loc_out and "L.X = 1;" in loc_out


# ---- binary / OMF / link / delphify / reach / editions / config / filler

def test_delphify_preserves_x87_modrm_opcode_extension() -> None:
    import capstone

    md = capstone.Cs(capstone.CS_ARCH_X86, capstone.CS_MODE_16)
    md.detail = True
    # mov bx, [bp+4]; mov ax, [bx]; fcomp dword ptr [bx] (D8 1F -> mod=0, reg=3, rm=7); ret
    code = bytearray(b"\x8b\x5e\x04\x8b\x07\xd8\x1f\xc3")
    assert delphify._rename_bx(code, 0, len(code), md)
    # rm changed from [bx]=7 to [di]=5 -> 0x1D, while reg stayed 3 (fcomp), NOT 7 (fdivr = 0x3D)!
    assert code[5:7] == b"\xd8\x1d"


def test_link_segment_bounds_and_no_relocations() -> None:
    data = bytearray(b"\x90" * 16)
    seg = link.Segment(data, 0, 16, has_relocations=False)
    assert seg.records == []
    with pytest.raises(ValueError, match="outside segment bounds"):
        seg.put(15, 0x1234)
    with pytest.raises(ValueError, match="outside segment bounds"):
        seg.put(-1, 0x1234)


def test_omf_rejects_truncated_records(tmp_path: Path) -> None:
    bad = tmp_path / "bad.obj"
    bad.write_bytes(b"\xa0\x10\x00\x01")
    with pytest.raises(ValueError, match="invalid OMF record length"):
        omf.read_omf(bad)


def test_reach_signed_jumps_and_editions_escapes() -> None:
    assert reach.INVERSE["js"] == "jns"
    assert reach.INVERSE["jo"] == "jno"
    assert reach.INVERSE["jp"] == "jnp"
    assert editions.value_of(r'"\x41\n"') == b"\x02A\n"


def test_config_validation_and_filler_safety(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    (tmp_path / "pas2bcc.toml").write_text('[editions.en]\nexe = "a.exe"\nmap_file = "a.map"\ndefines = "ENGLISH"\n')
    with pytest.raises(ValueError, match="defines must be a list"):
        config.load_config(tmp_path)

    (tmp_path / "pas2bcc.toml").write_text("")
    monkeypatch.setenv("PAS2BCC_BORLAND_IMAGE", "")
    assert config.load_config(tmp_path).borland_image == config.DEFAULT_BORLAND_IMAGE

    assert filler.plain_types('typedef uint16_t HDC;\nchar *S = "HDC";\nHDC X;\n') == '\nchar *S = "HDC";\nuint16_t X;\n'
    with pytest.raises(SystemExit, match="underflows"):
        filler.check_literals(b"\x02hi", 0x00010001, ["'hi'"], [])


# ---- asmopt.py

def test_asmopt_liveness_and_safety_fixes() -> None:
    # Indirect call reads DI; F_LXMUL@ reads BX/CX/AX/DX
    assert not asmopt.dead(["\tcall\tdword ptr es:[di+8]", "\tret\t"], 0, {"di"})
    assert not asmopt.dead(["\tcall\tfar ptr F_LXMUL@", "\tret\t"], 0, {"bx"})
    # xchg ax, di keeps both AL and AH tracked onto DI
    assert not asmopt.dead(["\txchg\tax,di", "\tmov\tbx,di", "\tret\t"], 0, {"ah"})
    # delphi_arith keeps add ax, -1 when next instruction reads CF (adc)
    assert asmopt.delphi_arith(["\tadd\tax,-1", "\tadc\tdx,0"]) == ["\tadd\tax,-1", "\tadc\tdx,0"]
    # odd_test leaves pre-existing shr al, 1; je untouched
    assert asmopt.odd_test(["\tshr\tal,1", "\tje\t@1@2"]) == ["\tshr\tal,1", "\tje\t@1@2"]
    # _es_di_free returns False across conditional branch
    assert not asmopt._es_di_free(["\tje\t@1@2", "\tcall\tfar ptr G"], 0)
    # far_table_2d sums multiple add di, k instead of string-concatenating them
    lines = [
        "\timul\tax,ax,10",
        "\tmov\tdx,word ptr [bp-2]",
        "\tinc\tdx",
        "\timul\tdx,dx,20",
        "\tmov\tdi,word ptr DGROUP:G",
        "\tadd\tdi,dx",
        "\tadd\tdi,ax",
        "\tadd\tdi,4",
        "\tadd\tdi,8",
        "\tpush\tword ptr DGROUP:G+2",
        "\tpush\tdi",
        "\tcall\tfar ptr F",
    ]
    out = asmopt.far_table_2d(lines)
    assert "\tdb\t81h,0C7h,12,0" in out  # 4 + 8 = 12, NOT 48!


def test_modular_split_exports_and_obj_cache_sources(tmp_path: Path) -> None:
    import os
    import subprocess
    import sys

    from pas2bcc import c_build, intrinsics, translate, vcl

    # Backward-compatible re-exports on translate and asmopt
    assert translate.Unsupported is intrinsics.Unsupported
    assert translate.INTRINSICS is intrinsics.INTRINSICS
    assert translate.ZERO_ARG_INTRINSICS is intrinsics.ZERO_ARG_INTRINSICS
    assert callable(vcl.vcl_assign) and callable(vcl.vcl_member) and callable(vcl.vcl_method)
    for name in ("far_args", "long_right_first", "enclosing_frame_kept", "rotate_loops", "table_first"):
        assert callable(getattr(asmopt, name))

    # c_build .obj cache key covers all asmopt*.py submodules
    names = {p.name for p in c_build._obj_cache_sources()}
    assert {
        "asmopt.py",
        "asmopt_arith.py",
        "asmopt_flow.py",
        "asmopt_index.py",
        "asmopt_pointers.py",
        "reach.py",
        "delphify.py",
    } <= names

    # Standalone script execution works even with PYTHONPATH cleared
    in_asm = tmp_path / "in.asm"
    out_asm = tmp_path / "out.asm"
    src_c = tmp_path / "src.c"
    in_asm.write_text("F\tproc\tfar\n\tmov\tax,1\n\tret\t\nF\tendp\n")
    src_c.write_text("int far pascal F(void);\n")
    env = {k: v for k, v in os.environ.items() if k != "PYTHONPATH"}
    subprocess.run([sys.executable, str(Path(asmopt.__file__).resolve()), str(in_asm), str(out_asm), str(src_c)],
                   check=True, env=env)
    assert out_asm.is_file()
