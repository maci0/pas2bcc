"""pascal.py, sema.py and translate.py on small hand-written units."""

from pathlib import Path

import pytest
from pas2bcc.convert import choice_vectors
from pas2bcc.pascal import ParseError, Routine, lex, parse, routines
from pas2bcc.sema import Program
from pas2bcc.translate import Output, Translator, Unsupported

UNIT = """unit Demo;
interface
type
  TCell = packed record Kind: Byte; Height: Word; end;
  TPair = record Flag: Byte; Value: Word; end;
  PCells = ^TCells;
  TCells = array[1..4] of TCell;
  TShape = packed record
    Tag: Byte;
    case Boolean of
      False: (Width: Word);
      True: (Low, High: Byte);
  end;
var
  Cells: PCells;
  Total: LongInt;
  Shape: TShape;
  Chosen: set of Byte;
  Shift: Integer;
  Grid: array[0..3, 0..4] of Word;
function Twice(Value: Integer): Integer;
function Funds(Owner: Byte): LongInt;
implementation
{$F+}
{ ADDRESS: MAIN 0x00010000 }
function Twice(Value: Integer): Integer;
begin
  Twice := Value * 2;
end;
{$F-}
{ ADDRESS: MAIN 0x00010010 }
procedure ClearKinds;
var I: Byte;
begin
  for I := 1 to 4 do
    Cells^[I].Kind := 0;
end;
{ ADDRESS: MAIN 0x00010030 }
procedure Scale(Factor: LongInt);
begin
  Total := Total * Factor;
  {$IFDEF ENGLISH} Total := 0; {$ENDIF}
end;
{ ADDRESS: MAIN 0x00010050 }
procedure Pick(Flag: Boolean);
begin
  if Flag then Total := 1 else Total := 2;
end;
{ ADDRESS: MAIN 0x00010070 }
procedure Classify(Kind: Byte);
begin
  case Kind of
    1: Total := 1;
    2, 3: Total := 2;
    4..5: Total := 3;
  else
    Total := 0;
  end;
end;
{ ADDRESS: MAIN 0x00010090 }
procedure SetHigh;
begin
  Shape.High := Shape.Tag;
end;
{ ADDRESS: MAIN 0x000100b0 }
procedure Mark(Kind: Byte);
begin
  if Kind in Chosen then Total := 1;
  if not (Kind in Chosen) then Total := Kind shr 2;
  Shape.Width := Abs(Shift) shr 1;
end;
{ ADDRESS: MAIN 0x000100d0 }
procedure Nested(Kind: Byte);
begin
  case Kind of
    1: if Total = 0 then Total := 1;
    2: Total := 2;
  end;
end;
{ ADDRESS: MAIN 0x000100f0 }
procedure ReadGrid(Row, Column: Integer);
begin
  Total := Grid[Row, Column];
end;
{ ADDRESS: MAIN 0x00010ef0 }
function Funds(Owner: Byte): LongInt;
begin
  Funds := Total;
end;
{ ADDRESS: MAIN 0x00010f00 }
procedure CompareCall(Price: LongInt);
begin
  if Price > Funds(1) then Total := 1;
  if Price < Funds(1) then Total := 2;
end;
end.
"""


def program(tmp: Path) -> Program:
    (tmp / "DEMO.PAS").write_text(UNIT, encoding="latin-1")
    return Program(tmp)


def translate(prog: Program, name: str, choices: tuple[int, ...] = ()) -> tuple[str, Output, Translator]:
    r = next(r for r in routines(prog.units["demo"]) if r.header.name == name)
    out = Output()
    tr = Translator(prog, "demo", r, out, lambda s: True, choices)
    return tr.translate(), out, tr


@pytest.fixture
def folder(tmp_path: Path) -> Path:
    return tmp_path


@pytest.fixture
def prog(folder: Path) -> Program:
    return program(folder)


def test_lexer_drops_inactive_conditional_arms_and_keeps_addresses() -> None:
    tokens = lex("{$IFDEF X} a {$ELSE} b {$ENDIF} { ADDRESS: MAIN 0x00000010 }\nprocedure")
    assert [t.text for t in tokens[:-1]] == ["b", "procedure"]
    assert tokens[1].address == 0x10
    assert [t.text for t in lex("{$IFDEF X} a {$ELSE} b {$ENDIF}", frozenset({"X"}))[:-1]] == ["a"]


def test_parse_reports_the_offset_of_a_syntax_error() -> None:
    with pytest.raises(ParseError, match="offset"):
        parse("unit X; interface implementation begin if then end.")


def test_routines_carry_address_and_far_switch(prog: Program) -> None:
    by_name = {r.header.name: r for r in routines(prog.units["demo"])}
    assert by_name["Twice"].address == 0x10000 and by_name["Twice"].header.far_switch
    assert not by_name["ClearKinds"].header.far_switch
    assert isinstance(by_name["Scale"], Routine)


def test_packed_record_has_no_alignment_and_plain_record_aligns_words(prog: Program) -> None:
    cell = prog.scopes["demo"]["tcell"].type
    pair = prog.scopes["demo"]["tpair"].type
    assert (cell.fields["height"][0], cell.size) == (1, 3)
    assert (pair.fields["value"][0], pair.size) == (2, 4)


def test_function_result_goes_through_a_result_local(prog: Program) -> None:
    text, _, _ = translate(prog, "Twice")
    assert text == "int Twice(int Value)\n{ int Result;\n  Result = Value * 2;\n  return Result; }"


def test_for_loop_uses_delphis_shape_and_low_bound_index(prog: Program) -> None:
    text, out, _ = translate(prog, "ClearKinds")
    assert "I = 1; goto body1;" in text and "next1: I++;" in text and "if (I != 4) goto next1;" in text
    assert "Cells[(I) - 1].kind = 0;" in text.replace("[I - 1]", "[(I) - 1]")
    assert out.structs["TCell"] == "struct TCell { uint8_t kind; uint16_t height; };"
    assert out.externs["Cells"] == "extern struct TCell *NEAR Cells;"


def test_longint_multiply_is_a_plain_c_product(prog: Program) -> None:
    text, _, _ = translate(prog, "Scale")
    assert "Total * Factor" in text
    assert "Total = 0" not in text  # the ENGLISH arm is not compiled


def test_a_long_compared_with_a_call_can_evaluate_the_call_first(prog: Program) -> None:
    plain, _, tr = translate(prog, "CompareCall")
    assert "Price > " in plain and [kind for _, kind in tr.points].count("long") == 2
    first, out, _ = translate(prog, "CompareCall", tuple(int(kind == "long") for _, kind in tr.points))
    assert "LONG_GREATER(Funds(1), Price) != 0" in first and "LONG_LESS(Funds(1), Price) != 0" in first
    assert out.externs["LONG_GREATER"] == "extern uint8_t LONG_GREATER(int32_t Right, int32_t Left);"


def test_if_has_a_goto_spelling_as_a_decision_point(prog: Program) -> None:
    plain, _, tr = translate(prog, "Pick")
    assert tr.points == [(2, "if")]
    assert "if (Flag) Total = 1; else Total = 2;" in plain
    spelled, _, _ = translate(prog, "Pick", (1,))
    assert "if (!(Flag)) goto f1; Total = 1; goto e1; f1: Total = 2; e1: ;" in spelled.replace("\n  ", " ")


def test_unsupported_construct_names_itself(prog: Program) -> None:
    r = parse("unit Y; interface implementation procedure P; label 1; begin goto 1; end; end.")
    tr = Translator(prog, "demo", routines(r)[0], Output(), lambda s: True)
    with pytest.raises(Unsupported, match="statement goto|label"):
        tr.translate()


def test_case_spellings(prog: Program) -> None:
    switch, _, tr = translate(prog, "Classify")
    assert tr.points == [(3, "case")]
    assert "switch (Kind) { case 1: Total = 1; break; case 2: case 3: Total = 2; break; case 4: case 5:" in switch
    assert "default: { Total = 0; } break;" in switch
    chain, _, _ = translate(prog, "Classify", (1,))
    assert "if (Kind == 1) Total = 1; else if (Kind == 2 || Kind == 3) Total = 2; else if ((Kind >= 4 && Kind <= 5))" in chain
    pinned, _, _ = translate(prog, "Classify", (2,))
    assert "_AL = Kind;\n  if (_AL == 1)" in pinned


def test_variant_record_is_a_union_of_offset_views(prog: Program) -> None:
    text, out, _ = translate(prog, "SetHigh")
    assert "Shape.v.high.high = Shape.v.tag.tag;" in text
    assert out.structs["TShape"] == ("struct TShape { union { struct { uint8_t tag; } tag; struct { uint8_t Pad[1]; "
                                     "uint16_t width; } width; struct { uint8_t Pad[1]; uint8_t low; } low; "
                                     "struct { uint8_t Pad[2]; uint8_t high; } high; uint8_t Size[3]; } v; };")


def test_set_membership_abs_and_logical_shift(prog: Program) -> None:
    text, _, _ = translate(prog, "Mark")
    member = "(_AL = Kind, _AH = 1, _DX = 32, SysSetMask(), _BX = _DX, Chosen[_BX] & _AL)"
    assert f"if ({member} != 0) Total = 1;" in text
    assert f"if ({member} == 0) Total = (int)((uint16_t)Kind >> 2);" in text
    assert "(int)((uint16_t)(__abs__(Shift)) >> 1)" in text


def test_if_arm_of_a_case_chain_keeps_the_next_arm(prog: Program) -> None:
    chain, _, _ = translate(prog, "Nested", (1,))
    assert "if (Kind == 1) { if (Total == 0) Total = 1; } else if (Kind == 2) Total = 2;" in chain


TEXTS = """unit Demo;
interface
type TName = string[20];
var Title: TName; Names: array[1..4] of string; Data: file; Count: Word;
implementation
{ ADDRESS: MAIN 0x00010000 }
procedure SetTitle(const Text: string);
begin
  Title := Text;
  Names[2] := Title + '!';
end;
{ ADDRESS: MAIN 0x00010010 }
function Echo(Text: string): string;
begin
  Echo := Text;
end;
{ ADDRESS: MAIN 0x00010030 }
procedure Load(var Total: LongInt; P: Pointer);
begin
  BlockRead(Data, Count, 2);
  BlockRead(Data, Total, 4);
end;
{ ADDRESS: MAIN 0x00010040 }
procedure Use;
var N: LongInt;
begin
  Load(N, nil);
  Title := Echo(Title);
end;
end.
"""


@pytest.fixture
def texts(folder: Path) -> Program:
    (folder / "DEMO.PAS").write_text(TEXTS, encoding="latin-1")
    return Program(folder)


def test_string_assignment_and_concatenation_use_the_runtime_calls(texts: Program) -> None:
    text, out, _ = translate(texts, "SetTitle")
    assert "PStrStore(Text, Title, 20);" in text
    assert 'PStrLoad(Temp1, Title); PStrCat(Temp1, CODE_TEXT("!")); PStrStore(Temp1, Names[2 - 1], 255);' in text
    assert out.externs["PStrCat"].startswith("/* STRING RESULT */")


def test_string_function_writes_its_hidden_result_and_copies_a_value_parameter(texts: Program) -> None:
    text, _, _ = translate(texts, "Echo")
    assert text.startswith("/* STRING RESULT */\nvoid NEAR Echo(uint8_t *Result, uint8_t *TextArg)")
    assert "StrParam(Text, TextArg);" in text and "PStrStore(Text, Result, 255);" in text


def test_blockread_takes_addresses_and_a_nil_result(texts: Program) -> None:
    text, _, _ = translate(texts, "Load")
    assert "BlockRead(Data, &Count, 2, 0);" in text and "BlockRead(Data, Total, 4, 0);" in text


def test_reference_parameters_are_named_by_position(texts: Program) -> None:
    text, out, _ = translate(texts, "Use")
    assert "Load(&N, 0);" in text and "Echo(Temp1, Title); PStrStore(Temp1, Title, 20);" in text
    assert out.externs["Load"].startswith("/* REF ARGS 1 */ ")
    assert out.externs["Echo"].startswith("/* STRING RESULT */ /* REF ARGS 1 */ ")


def test_a_word_cell_can_form_its_columns_offset_first(prog: Program) -> None:
    plain, _, tr = translate(prog, "ReadGrid")
    assert "Grid[Row][Column]" in plain and (3, "index") in tr.points
    scaled, _, _ = translate(prog, "ReadGrid", tuple(2 * (kind == "index") for _, kind in tr.points))
    assert "(_DX = Column * 2, *(uint16_t NEAR *)&((uint8_t NEAR *)Grid)[Row * sizeof(Grid[0]) + _DX])" in scaled


def test_choice_vectors_cover_the_largest_option_count_of_a_kind() -> None:
    alike, others = choice_vectors([(2, "index"), (3, "index")])
    assert alike == [(0, 0), (1, 1), (2, 2)]
    assert (0, 2) in others and not set(alike) & set(others)


def test_parse_delphi6_launcher_constructs() -> None:
    dpr = parse("program Launcher; uses Windows, Assets in 'ASSETS.PAS', Paint in 'PAINT.PAS'; begin end.")
    assert dpr.uses == ["Windows", "Assets", "Paint"]

    unit = parse("""unit Demo;
interface
type
  TCallback = procedure(var A: PChar); cdecl;
  TDwmFn = function(Wnd: Word): Integer; stdcall;
procedure Run(out Code: Integer; Flag: Boolean = False); overload; stdcall;
implementation
procedure Run(out Code: Integer; Flag: Boolean = False);
var
  Fn: TDwmFn;
begin
  @Fn := nil;
  try
    Code := 0;
  except
    on EAbort do Code := 1;
    on E: Exception do Code := 2;
  else
    Code := 3;
  end;
end;
initialization
finalization
  Run(Code);
end.
""")
    r = routines(unit)[0]
    assert [p.mode for p in r.header.params] == ["out", ""]
    assert r.header.params[1].default == ("name", "False")
    assert r.body[1][0] == ("assign", ("addr", ("name", "Fn")), ("nil",))
    assert r.body[1][1][0] == "try" and r.body[1][1][2] == "except"
    assert [h[0] for h in r.body[1][1][3]] == ["on", "on", "else"]


def test_parse_malformed_inputs_raise_parse_error() -> None:
    with pytest.raises(ParseError, match="unterminated asm"):
        parse("unit X; interface implementation procedure P; asm mov ax, 1")
    with pytest.raises(ParseError):
        parse("unit X; interface")
    with pytest.raises(ParseError, match="expected string path"):
        parse("program P; uses A in ; begin end.")


def _translate_unit(tmp_path: Path, sources: dict[str, str], unit: str, routine_name: str):
    for fname, content in sources.items():
        (tmp_path / fname).write_text(content, encoding="latin-1")
    p = Program(tmp_path)
    out = Output()
    r = next(d for d in p.units[unit].implementation if isinstance(d, Routine) and d.header.name == routine_name)
    tr = Translator(p, unit, r, out, lambda _s: True)
    return tr.translate(), out


def test_sets_intrinsics_and_builtin_consts(tmp_path: Path) -> None:
    text, out = _translate_unit(tmp_path, {"SETDEMO.PAS": """unit SetDemo;
interface
type
  TSmall = set of 0..7;
  TWide = set of 0..15;
  TColor = (cRed, cGreen, cBlue);
var
  S1: TSmall;
  S2: TWide;
  K: Byte;
  L: LongInt;
  D: Double;
  P: Pointer;
procedure Demo(Btn: TMouseButton; out Flag: Boolean; Shift: TShiftState = []);
implementation
procedure Demo(Btn: TMouseButton; out Flag: Boolean; Shift: TShiftState = []);
begin
  S1 := [0, 2, 4..5];
  S1 := S1 + [1];
  S1 := S1 - [2];
  Flag := (Btn = mbLeft) and (K in S1) and not (K in S2) and (K in [1, 3..5]) and Odd(K);
  Include(S1, 3);
  Exclude(S1, 0);
  L := Abs(L) + Round(D / 2.0) + SizeOf(S2) + Low(TColor) + High(TColor);
  K := Lo(Swap(Word(K))) + Hi(Word(K)) + Ord(Chr(Succ(Pred(K))));
  Flag := Assigned(P) and (P <> Ptr(1, 2));
end;
end.
"""}, "setdemo", "Demo")
    assert "uint8_t *Flag" in text
    assert "S1 = 0x35;" in text
    assert "S1 = S1 | 2;" in text
    assert "S1 = S1 & ~4;" in text
    assert "((_CL = K, _CL) < 8 && (_AL = 1, _AL <<= _CL, S1 & _AL))" in text
    assert "!((_CL = K, _CL) < 16 && (_AX = 1, _AX <<= _CL, S2 & _AX))" in text
    assert "(K == 1 || (K >= 3 && K <= 5))" in text
    assert "(K & 1)" in text
    assert "LONG_ABS(L)" in text and "LONG_ABS" in out.externs
    assert "((int32_t)(D / 2.0))" in text
    assert "0x2" in text
    assert "(S1 |= (uint8_t)(1 << 3));" in text
    assert "(S1 &= ~(uint8_t)(1 << 0));" in text
    assert "(P != 0)" in text


def test_file_io_strings_try_and_loops(tmp_path: Path) -> None:
    text, out = _translate_unit(tmp_path, {"IODEMO.PAS": """unit IoDemo;
interface
var
  F: file;
  T: Text;
  S: string;
  P: Pointer;
  X: Integer;
procedure Run(var Buf; Count: Word);
procedure CallRun;
implementation
procedure Run(var Buf; Count: Word);
var
  I: Integer;
begin
  FillChar(Buf, Count, 0);
  Move(P^, Buf, Count);
  AssignFile(F, 'a.bin');
  Reset(F, 1);
  BlockRead(F, P^, Count);
  Seek(F, FileSize(F));
  CloseFile(F);
  Assign(T, 'a.txt');
  Reset(T);
  ReadLn(T, S);
  Read(T, X);
  Close(T);
  if (S = 'ok') and (Copy(S, 1, 2) <> 'no') and FileExists(S) then
  begin
    Delete(S, 1, 1);
    Insert('x', S, 1);
    X := StrToInt(IntToStr(Pos('x', S))) + IOResult;
  end;
  try
    for I := 1 to 10 do
    begin
      if I = 3 then Continue;
      if I = 5 then Break;
    end;
  finally
    Randomize;
    Halt(0);
  end;
end;
procedure CallRun;
begin
  Run(P^, 4);
end;
end.
"""}, "iodemo", "Run")
    assert "FillChar(Buf, Count, 0);" in text
    assert "Move(P, Buf, Count);" in text
    assert "AssignFile(F, CODE_TEXT(\"a.bin\"));" in text
    assert "ResetFile(F, 1);" in text
    assert "BlockRead(F, P, Count, 0);" in text
    assert "SeekFile(F, FileSize(F));" in text
    assert "CloseFile(F);" in text
    assert "AssignText(T, CODE_TEXT(\"a.txt\"));" in text
    assert "ResetText(T);" in text
    assert "ReadLnEnd((ReadString(T, S, 255), T));" in text
    assert "ReadEnd((X = ReadInteger(T), T));" in text
    assert "CloseText(T);" in text
    assert "PStrDiffer(S, CODE_TEXT(\"ok\")) == 0" in text
    assert "SysCopy(Temp" in text and "SysDelete(S, 1, 1);" in text and "SysInsert(" in text
    assert "TryEnter();" in text and "TryFinally();" in text and "TryEnd();" in text
    assert "goto next1;" in text and "goto out1;" in text and "out1: ;" in text
    assert "Randomize();" in text and "SysHalt()" in text
    assert "PStrDiffer" in out.externs and "FileExists" in out.externs

    call_text, _ = _translate_unit(tmp_path, {"IODEMO.PAS": (tmp_path / "IODEMO.PAS").read_text(encoding="latin-1")}, "iodemo", "CallRun")
    assert "Run(P, 4);" in call_text


def test_records_casts_methods_procs_and_scoping(tmp_path: Path) -> None:
    sources = {
        "TYPES.PAS": """unit Types;
interface
type
  TBase = object
    Text: Integer;
    procedure Draw(V: Integer);
    procedure Refresh;
  end;
  TChild = object(TBase)
    procedure Draw(V: Integer);
  end;
  TProc = procedure(X: Integer);
var
  Anon: record
    A, B: Word;
  end;
implementation
procedure TBase.Draw(V: Integer); begin Text := V; end;
procedure TBase.Refresh; begin Text := 0; end;
procedure TChild.Draw(V: Integer);
begin
  inherited Draw(V);
  Refresh;
  Text := V + 1;
end;
end.
""",
        "USE.PAS": """unit Use;
interface
uses Types;
procedure Worker(X: Integer);
procedure Invoke(Cb: TProc; Pt: TPoint; Raw: LongInt; Sel: LongInt; Defaulted: Integer = 7);
procedure Caller;
implementation
const
  Factor = 2.5;
  LabelText = 'hi';
procedure Worker(X: Integer); begin end;
procedure Invoke(Cb: TProc; Pt: TPoint; Raw: LongInt; Sel: LongInt; Defaulted: Integer = 7);
const
  Table: array[0..2] of Byte = (1, 2, 3);
var
  Sz: Word;
  P: Pointer;
begin
  Sz := SizeOf(Types.TBase) + Anon.A + Table[0] + Defaulted;
  TPoint(Raw).X := Pt.Y;
  P := Pointer(Raw);
  case Sel of
    0..100: Sz := Round(Factor);
  end;
  Cb := Worker;
  P := @Worker;
end;
procedure Caller;
var
  Pt: TPoint;
begin
  Invoke(Worker, Pt, 0, 1);
end;
end.
""",
    }
    child_text, _ = _translate_unit(tmp_path, sources, "types", "TChild.Draw")
    assert "TBase__Draw(V, Self);" in child_text
    assert "TBase__Refresh(Self);" in child_text
    assert "((struct TChild *)Self)->text = V + 1;" in child_text

    invoke_text, invoke_out = _translate_unit(tmp_path, sources, "use", "Invoke")
    assert "static uint8_t Table[3] = { 1, 2, 3 };" in invoke_text
    assert "struct TPoint Pt" in invoke_text
    assert "(*(struct TPoint *)(&Raw)).x = Pt.y;" in invoke_text
    assert "if ((Sel >= 0 && Sel <= 0x64))" in invoke_text
    assert "Cb = (void *)Worker;" in invoke_text
    assert "P = (void *)Worker;" in invoke_text
    assert "AnonRec" in invoke_out.structs

    caller_text, _ = _translate_unit(tmp_path, sources, "use", "Caller")
    assert "Invoke((void *)Worker, Pt, 0, 1, 7);" in caller_text


def test_vcl_parents_ctors_nested_and_arity_guards(tmp_path: Path) -> None:
    src = {
        "VCLDEMO.PAS": """unit VclDemo;
interface
type
  TMyForm = class(TForm)
    Img: TImage;
    Tmr: TTimer;
    Mp: TMediaPlayer;
    Flag: Byte;
    constructor Create(X: Integer);
    destructor Destroy;
    procedure Work;
  end;
  TCustom = class(TCustomParent)
    Val: Word;
    procedure SetVal(V: Word);
  end;
  TRec = object
    procedure Ping;
  end;
implementation
constructor TMyForm.Create(X: Integer);
begin
  Flag := X;
end;
destructor TMyForm.Destroy;
begin
  Img.Free;
end;
procedure TMyForm.Work;
var
  R: TRec;
  P: Pointer;
  N: LongInt;
  procedure Helper(A: Integer);
  begin
  end;
begin
  Helper(Img.Width + Tmr.Interval);
  Img.Refresh;
  Tmr.Enabled := False;
  N := Tmr.Tag + Mp.Position;
  Mp.Stop;
  Self.Hide;
  with R do Ping;
end;
procedure TCustom.SetVal(V: Word);
begin
  Val := V;
end;
procedure TRec.Ping;
begin
end;
end.
""",
    }
    for fname, content in src.items():
        (tmp_path / fname).write_text(content, encoding="latin-1")
    p = Program(tmp_path, external_sizes={"TCustomParent": 16})

    def tr_one(name: str):
        out = Output()
        r = next(d for d in p.units["vcldemo"].implementation if isinstance(d, Routine) and d.header.name == name)
        return Translator(p, "vcldemo", r, out, lambda _s: True).translate(), out

    ctor, _ = tr_one("TMyForm.Create")
    assert "void * TMyForm__Create(int X, uint8_t Alloc, void *Self)" in ctor
    assert "return Self;" in ctor

    dtor, _ = tr_one("TMyForm.Destroy")
    assert "void TMyForm__Destroy(uint8_t Free, void *Self)" in dtor
    assert "TObject__Free(" in dtor

    work, out = tr_one("TMyForm.Work")
    assert "Helper(" in work and ", _BP);" in work
    assert "extern void NEAR Helper(int A, uint16_t Enclosing);" in out.externs["Helper"]
    assert "TControl__Refresh(" in work
    assert "TMediaPlayer__Stop(" in work
    assert "TForm__Hide(Self);" in work
    assert "TRec__Ping(&R);" in work

    custom, cout = tr_one("TCustom.SetVal")
    assert "uint8_t Pad0[16]; uint16_t val;" in cout.structs["TCustom"]
    assert "((struct TCustom *)Self)->val = V;" in custom

    # 1-arg FreeMem (Delphi 2+) lowers to SysFreeMem; 0-arg raises Unsupported
    r_one = parse("unit B; interface implementation procedure P(X: Pointer); begin FreeMem(X); end; end.")
    one_c = Translator(p, "vcldemo", routines(r_one)[0], Output(), lambda _s: True).translate()
    assert "SysFreeMem(X);" in one_c
    r_bad = parse("unit B; interface implementation procedure P(X: Pointer); begin FreeMem(); end; end.")
    with pytest.raises(Unsupported, match="FreeMem arguments"):
        Translator(p, "vcldemo", routines(r_bad)[0], Output(), lambda _s: True).translate()


def test_forward_class_vcl_setters_with_and_win_apis(tmp_path: Path) -> None:
    sources = {
        "DEMO.PAS": """unit Demo;
interface
type
  TFwdForm = class;
  THolder = record
    Form: TFwdForm;
    Bmp: TBitmap;
    Count: Integer;
  end;
  PHolder = ^THolder;
  TEntry = class
    Value: Integer;
  end;
  TAtlasFn = function(X, Y: Word): Word;
  TSmallBits = set of 0..7;
  TFwdForm = class(TForm)
    Img: TImage;
    Tmr: TTimer;
    Mp: TMediaPlayer;
    procedure Run(H: PHolder; Lookup: TAtlasFn; Mask: Byte);
  end;
implementation
const
  Dot = '.';
procedure TakePtr(P: Pointer); begin end;
procedure TFwdForm.Run(H: PHolder; Lookup: TAtlasFn; Mask: Byte);
var
  B: TBitmap;
  E: TEntry;
  Sr: TSearchRec;
  F: TextFile;
  S, OutS: string;
  Pt: TPoint;
  N: LongInt;
begin
  B := TBitmap.Create;
  B.LoadFromFile(S + '.bmp');
  B.Width := 32;
  N := B.Height + MaxLongInt + Lookup(1, 2);
  E := TEntry.Create;
  E.Free;
  with Img do
  begin
    Left := 10;
    Width := 64;
    Canvas.Draw(0, 0, B);
  end;
  with H^ do
  begin
    N := N + Count;
    TakePtr(@Count);
    Form.Show;
  end;
  Screen.Cursor := crNoDrop;
  Application.ProcessMessages;
  GetCursorPos(PPoint(@Pt)^);
  WinProcs.BitBlt(Img.Canvas.Handle, 0, 0, 16, 16, B.Canvas.Handle, 0, 0, WinTypes.SRCCOPY);
  if 3 in TSmallBits(Mask) then
    Close;
  if S <> IntToStr(N) + 'px' then
    OutS := Dot;
  AssignFile(F, S + 'a.dat');
  Reset(F);
  CloseFile(F);
  if FindFirst('*.*', faAnyFile, Sr) = 0 then
  begin
    FindNext(Sr);
    FindClose(Sr);
  end;
end;
end.
""",
    }
    text, out = _translate_unit(tmp_path, sources, "demo", "TFwdForm.Run")
    assert "TBitmap__Create((_AL = 1, _AL), TBitmap_VMT)" in text
    assert "+ 0x30))(" in text
    assert "+ 0x28))(0x20, B);" in text
    assert "+ 0x18))(B)" in text
    assert "TObject__Create((_AL = 1, _AL), TEntry_VMT)" in text
    assert "TControl__SetLeft(0xA," in text
    assert "TControl__SetWidth(0x40," in text
    assert "TCanvas__Draw(0, 0, B, TImage__GetCanvas(" in text
    assert "TForm__Show(" in text
    assert "TScreen__SetCursor(-12, Screen);" in text
    assert "TApplication__ProcessMessages(Application);" in text
    assert "BitBlt(TCanvas__GetHandle(TImage__GetCanvas(" in text
    assert "0xcc0020)" in text
    assert "(((uint8_t)(Mask)) & 8) != 0" in text
    assert "TForm__Close(Self);" in text
    assert "AssignText(F," in text and "ResetText(F);" in text and "CloseText(F);" in text
    assert "FindFirst(" in text and "FindNext(&Sr)" in text and "FindClose(&Sr)" in text
    assert "uint8_t Temp1[256];" in text
    assert "uint8_t Temp2[256];" not in text
    assert "((uint16_t (*)(uint16_t X, uint16_t Y))Lookup)(1, 2)" in text
    assert "MaxLongInt" not in out.externs


def test_object_vmt_ctors_dtors_new_dispose_and_untyped_alias(tmp_path: Path) -> None:
    sources = {
        "OBJS.PAS": """unit Objs;
interface
type
  TBaseCtrl = object
    X, Y: Integer;
    Flag: Byte;
    procedure Activate; virtual;
  end;
  TSubCtrl = object(TBaseCtrl)
    Extra: Word;
    procedure Draw(var Slot); virtual;
    constructor Init(A, B: Integer);
    destructor Done;
  end;
  PSubCtrl = ^TSubCtrl;
  TChildCtrl = object(TSubCtrl)
    constructor Init(A, B: Integer);
    destructor Done;
  end;
procedure UseObjects(var RawSlot);
implementation
procedure TBaseCtrl.Activate;
begin
  Flag := 1;
end;
procedure TSubCtrl.Draw(var Slot);
var
  Bmp: TBitmap absolute Slot;
begin
  Bmp.Free;
  TBitmap(Slot).Free;
end;
constructor TSubCtrl.Init(A, B: Integer);
begin
  X := A;
  Y := B;
end;
destructor TSubCtrl.Done;
begin
  Extra := 0;
end;
constructor TChildCtrl.Init(A, B: Integer);
begin
  inherited Init(A, B);
  Activate;
end;
destructor TChildCtrl.Done;
begin
  inherited Done;
end;
procedure UseObjects(var RawSlot);
var
  P: PSubCtrl;
  S: TSubCtrl;
  N: ^Integer;
begin
  P := New(PSubCtrl, Init(1, 2));
  P^.Draw(RawSlot);
  Dispose(P, Done);
  S.Init(3, 4);
  S.Done;
  New(N);
  Dispose(N);
end;
end.
""",
    }
    ctor, cout = _translate_unit(tmp_path, sources, "objs", "TChildCtrl.Init")
    assert "uint16_t Vmt, void *Self" in ctor
    assert "if (ObjectInit(5)) {" in ctor
    assert "TSubCtrl__Init(A, B, (_AX = 0, _AX), Self);" in ctor
    assert "+ 0x8))(Self);" in ctor
    assert "return Self;" in ctor
    assert "uint16_t Vmt;" in cout.structs["TChildCtrl"]

    dtor, _ = _translate_unit(tmp_path, sources, "objs", "TChildCtrl.Done")
    assert "uint16_t Outermost, void *Self" in dtor
    assert "TSubCtrl__Done((_AX = 0, _AX), Self);" in dtor
    assert "ObjectDone(5);" in dtor

    draw, _ = _translate_unit(tmp_path, sources, "objs", "TSubCtrl.Draw")
    assert "TObject__Free((*(void *(*))Slot));" in draw
    assert "&(*Slot)" not in draw

    use, _ = _translate_unit(tmp_path, sources, "objs", "UseObjects")
    assert "TSubCtrl__Init(1, 2, (_AX = (uint16_t)(TSubCtrl_VMT), _AX), 0);" in use
    assert "+ 0xc))(RawSlot, P);" in use
    assert "TSubCtrl__Done((_AX = 1, _AX), P);" in use
    assert "TSubCtrl__Init(3, 4, (_AX = (uint16_t)(TSubCtrl_VMT), _AX), &S);" in use
    assert "TSubCtrl__Done((_AX = 0, _AX), &S);" in use
    assert "N = GetMem(0x2);" in use
    assert "FreeMem(*(TObject *)&N, 0x2);" in use


def test_delphi_strings_list_rtti_exceptions_defaults_and_events(tmp_path: Path) -> None:
    sources = {
        "D6DEMO.PAS": """unit D6Demo;
interface
type
  TNotify = procedure(Sender: TObject) of object;
  TMain = class(TForm)
    OnDone: TNotify;
    procedure Handler(Sender: TObject);
    procedure Demo(Obj: TObject; Items: array of Integer);
  end;
procedure WithDefault(A: Integer; B: Integer = 9);
implementation
procedure WithDefault(A: Integer; B: Integer);
begin
end;
procedure TMain.Handler(Sender: TObject);
begin
end;
procedure TMain.Demo(Obj: TObject; Items: array of Integer);
var
  SL: TStringList;
  L: TList;
  S: string;
  R, R1, R2: TRect;
  N: Integer;
begin
  WithDefault(1);
  Application.OnActivate := Handler;
  OnDone := Handler;
  OnDone := nil;
  SL := TStringList.Create;
  N := SL.Count + SL.Add(Trim(S)) + SL.IndexOf(S);
  SL.Clear;
  L := TList.Create;
  N := L.Count + L.Add(Obj) + L.Remove(Obj);
  L.Clear;
  SetLength(S, 5);
  N := Low(Items) + High(Items) + MulDiv(1, 2, 3);
  if IntersectRect(R, R1, R2) and (Obj is TMain) then
    (Obj as TMain).Handler(Obj);
  try
    if N < 0 then
      raise Exception.Create;
  except
    on E: Exception do
      raise;
  end;
end;
end.
""",
    }
    text, _ = _translate_unit(tmp_path, sources, "d6demo", "TMain.Demo")
    assert "WithDefault(1, 9);" in text
    assert "+ 149)).Code = (void *)TMain__Handler;" in text
    assert "->ondone.Code = (void *)TMain__Handler;" in text
    assert "->ondone.Code = 0;" in text
    assert "TStrings__GetCount(SL)" in text and "TStrings__Add(" in text and "TStrings__Clear(SL);" in text
    assert "TList__GetCount(L)" in text and "TList__Add(Obj, L)" in text and "TList__Remove(Obj, L)" in text
    assert "S[0] = (uint8_t)5;" in text
    assert "Items_High" in text and "MulDiv(1, 2, 3)" in text
    assert "IntersectRect(&R, &R1, &R2)" in text
    assert "TObject__InheritsFrom(Obj, TMain_VMT)" in text
    assert "TMain__Handler(Obj, TObject__AsClass(Obj, TMain_VMT));" in text
    assert "SysRaise(" in text and "SysReRaise();" in text
    assert "void *E = ExceptObject;" in text


def test_dynamic_arrays_sets_properties_and_method_ptrs(tmp_path: Path) -> None:
    sources = {
        "MODERN.PAS": """unit Modern;
interface
uses SysUtils, Classes, Graphics, Windows;
type
  TIntArr = array of Integer;
  TAction = procedure;
  TCallback = procedure(X: Integer) of object;
  TPointRec = record X, Y: Integer; end;
  PPointRec = ^TPointRec;
  TWidget = class(TCustomControl)
  private
    FVal: Integer;
    procedure SetVal(V: Integer);
    procedure OnTick(X: Integer);
  public
    property Val: Integer read FVal write SetVal;
    procedure Run(CB: TCallback; Act: TAction; P: PPointRec; Raw: Pointer; var Buf);
    procedure ShortImpl(A, B: Integer);
  end;
function SplitDefault(const A: string; const B: string = 'ok'): string;
implementation
const
  GoodBytes = [1, 2, 5];
  Url = 'http://x/' + 'v' + '/';
function SplitDefault(const A, B: string): string;
begin
  Result := A + B;
end;
function Helper(X: Integer): Integer;
begin
  Result := X + 1;
end;
procedure TWidget.SetVal(V: Integer);
begin
  FVal := V;
end;
procedure TWidget.OnTick(X: Integer);
begin
  FVal := X;
end;
procedure TWidget.ShortImpl;
begin
  FVal := A + B;
end;
procedure TWidget.Run(CB: TCallback; Act: TAction; P: PPointRec; Raw: Pointer; var Buf);
const
  Labels: array[0..1] of PChar = ('ONE', 'TWO');
  Origin: TPointRec = (X: 3; Y: 4);
var
  Arr, Sub: TIntArr;
  BigSet: set of Byte;
  R: Real;
  S: string;
  SR: TSearchRec;
  Flush: TAction;
  N: Integer;
  TI: Pointer;
begin
  Val := 7;
  SetLength(Arr, 4);
  Sub := Copy(Arr, 1, 2);
  N := Length(Arr) + Low(Arr) + High(Arr) + P.X + Origin.Y;
  Include(BigSet, 42);
  Exclude(BigSet, 42);
  if (Byte(N) in GoodBytes + [9]) and (csOpaque in ControlStyle) then
    Invalidate;
  while SysUtils.GetEnvironmentVariable('X') <> '' do
    Break;
  repeat
    S := SplitDefault('a') + Url;
  until Trim(S) <> '';
  if (Self is Graphics.TBitmap) or (Self is ClassType) then
    S := Format('%d %s', [N, Labels[0]]);
  CB(N);
  Act;
  @Flush := GetProcAddress(HInstance, 'Flush');
  Classes.AllocateHWnd(OnTick);
  RegisterIntegerConsts(TypeInfo(TColor), Helper, Helper);
  TI := SR.FindData;
  R := 1.5;
  N := Round(R + 1.0);
  Move(Buf, Raw^, 4);
end;
end.
""",
    }
    text, out = _translate_unit(tmp_path, sources, "modern", "TWidget.Run")
    assert "TWidget__SetVal(7, Self);" in text
    assert "DynArraySetLength(&Arr, 4);" in text
    assert "DynArrayCopy(Arr, 1, 2)" in text
    assert "DynArrayLength(Arr)" in text
    assert "(*P).x" in text
    assert "BigSet)[0x2A >> 3] |= " in text and "BigSet)[0x2A >> 3] &= ~" in text
    assert "SysGetEnvironmentVariable(" in text
    assert "SplitDefault(" in text
    assert "TObject__InheritsFrom(Self, TBitmap_VMT)" in text
    assert "TObject__ClassType(Self)" in text
    assert "CB.Code)(N, CB.Self);" in text
    assert "Act)();" in text
    assert "MakeMethod((void *)TWidget__OnTick, Self)" in text
    assert "TColor_TypeInfo" in text and "(void *)Helper" in text
    assert "TSearchRecWin32" in text
    assert "DoubleFromReal(R)" in text
    assert "TCustomControl__Invalidate(Self);" in text
    assert "Labels" in text and '"ONE"' in text

    short_c, _ = _translate_unit(tmp_path, sources, "modern", "TWidget.ShortImpl")
    assert "->fval = A + B;" in short_c


def test_program_search_paths_exclude_and_include_dpr(tmp_path: Path) -> None:
    main_dir = tmp_path / "main"
    extra_dir = tmp_path / "extra"
    main_dir.mkdir()
    extra_dir.mkdir()
    (main_dir / "APP.DPR").write_text(
        "program App; uses Extra; procedure Go; begin Ping; end; begin Go; end.\n",
        encoding="latin-1",
    )
    (main_dir / "SKIPME.PAS").write_text(
        "unit SkipMe; interface implementation end.\n",
        encoding="latin-1",
    )
    (extra_dir / "EXTRA.PAS").write_text(
        "unit Extra; interface procedure Ping; implementation procedure Ping; begin end; end.\n",
        encoding="latin-1",
    )
    prog = Program(
        main_dir,
        entry_dpr="APP.DPR",
        search_paths=(extra_dir,),
        exclude=("skipme",),
        include_program=True,
    )
    assert "app" in prog.units and "extra" in prog.units and "skipme" not in prog.units
    app_u = prog.units["app"]
    go = next(r for r in app_u.implementation if isinstance(r, Routine) and r.header.name == "Go")
    c_text = Translator(prog, "app", go, Output(), lambda _s: True).translate()
    assert "Ping();" in c_text


def test_tp_oop_ancestor_inline_asm_short_string_and_fold_safety(tmp_path: Path) -> None:
    sources = {
        "ZOOFIX.PAS": """unit ZooFix;
interface
type
  TBase = object
    X: Integer;
    constructor Init(V: Integer);
  end;
  TChild = object(TBase)
    constructor Init(V: Integer);
  end;
  IFoo = dispinterface
    ['{00000000-0000-0000-0000-000000000001}']
    procedure Ping; dispid 1;
    property Count: Integer dispid 2;
  end;
resourcestring
  SGreeting = 'hi';
implementation
const
  NegSum = 10 + (-3);
constructor TBase.Init(V: Integer);
begin
  X := V;
end;
constructor TChild.Init(V: Integer);
var
  S: string[20];
  R: TRect;
  procedure LocalFwd; forward;
  procedure LocalFwd;
  begin
  end;
begin
  TBase.Init(V + NegSum);
  R.Assign(0, 0, 10, 10);
  Str(V:4, S);
  asm nop end;
  LocalFwd;
end;
procedure ShortVal(S: string[20]);
begin
  WriteLn(S:10);
end;
end.
\x1aignored trailing dos eof garbage""",
    }
    text, _ = _translate_unit(tmp_path, sources, "zoofix", "TChild.Init")
    assert "TBase__Init(" in text
    assert "TRect__Assign(0, 0, 0xA, 0xA, &R);" in text
    assert "SysStr(V, S);" in text
    assert "/* asm */ ;" in text

    short_c, _ = _translate_unit(tmp_path, sources, "zoofix", "ShortVal")
    assert "PStrStore(SArg, S, 20);" in short_c

    # Program headers with (Input, Output), libraries with exports, and headerless programs
    assert parse("program Demo(Input, Output); begin end.").name == "Demo"
    assert parse("library LibDemo; procedure P; begin end; exports P; begin end.").name == "LibDemo"
    assert parse("uses SysUtils; begin end.").name == "Program"
    assert parse("unit Cond; {$IF True} {$ELSEIF False} {$ELSE} {$IFEND} interface implementation end.").name == "Cond"


def test_segofs_assert_single_element_const_and_win32_apis(tmp_path: Path) -> None:
    sources = {
        "EXTRA.PAS": """unit Extra;
interface
procedure Demo(Wnd: HWND; var Obj: HGDIOBJ);
implementation
procedure FreeObj(var H: HGDIOBJ);
begin
  if H <> 0 then
    DeleteObject(H);
end;
procedure Demo(Wnd: HWND; var Obj: HGDIOBJ);
const
  OneName: array[0..0] of PChar = ('Font');
var
  DC: HDC;
  Font: HFONT;
  Dummy: THandle;
  B: Byte;
  W: Word;
begin
  Font := 0;
  FreeObj(HGDIOBJ(Font));
  DC := GetDCEx(Wnd, 0, DCX_CACHE or DCX_CLIPCHILDREN);
  MsgWaitForMultipleObjects(0, Dummy, False, 10, QS_ALLINPUT);
  Mem[$B800:0] := 7;
  B := Mem[$B800:2];
  W := MemW[$B800:4];
  Assert(B = 7);
  Assert(W <> 0, 'bad');
  ReleaseDC(Wnd, DC);
  FreeObj(Obj);
end;
end.
""",
    }
    text, out = _translate_unit(tmp_path, sources, "extra", "Demo")
    assert 'static uint8_t *OneName[1] = { "Font" };' in text
    assert "FreeObj(&Font);" in text
    assert "GetDCEx(Wnd, 0, 2 | 8)" in text
    assert "MsgWaitForMultipleObjects(0, &Dummy, 0, 0xA, 0xff);" in text
    assert "(*(uint8_t *)MK_FP(0xB800, 0)) = 7;" in text
    assert "B = (*(uint8_t *)MK_FP(0xB800, 2));" in text
    assert "W = (*(uint16_t *)MK_FP(0xB800, 4));" in text
    assert "SysAssert(B == 7);" in text
    assert 'SysAssertMsg(W != 0, CODE_TEXT("bad"));' in text
    assert "MK_FP" in out.externs





