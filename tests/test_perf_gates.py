"""Deterministic work-counter performance regression gates (no wall-clock assertions)."""

from __future__ import annotations

import importlib.util
import re
import subprocess
from html.parser import HTMLParser
from pathlib import Path

import pytest

from pas2bcc import asmopt, cases, loops, operands, sema, sums


def _synthetic_c(routines: int = 40, macros: int = 60) -> str:
    lines = [f"#define CONST_{i} {i}" for i in range(macros)]
    lines.append("typedef struct { int X, Y; uint16_t Tile; } TSlot;")
    lines.append("extern TSlot *SlotPtr;")
    lines.append("extern int Map[8][8];")
    for r in range(routines):
        lines.append(
            f"int R{r}(int A, int B) {{ "
            f"int V = (A + B) + (Map[A][B] - SlotPtr->X) + CONST_{r % macros}; "
            f"if (V - 1 + A == 0) return V + 2 + B; "
            f"return (uint8_t)(A + B + 1) + V; }}"
        )
    return "\n".join(lines) + "\n"


def test_asmopt_helper_uses_zero_subprocesses(monkeypatch: pytest.MonkeyPatch) -> None:
    """In-process asmopt test helper must not spawn subprocesses."""
    spec = importlib.util.spec_from_file_location("test_asmopt_mod", Path(__file__).with_name("test_asmopt.py"))
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)

    def forbid(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("subprocess.run called inside in-process asmopt test helper")

    monkeypatch.setattr(subprocess, "run", forbid)
    out = mod.run("\tles\tbx,dword ptr [bp+6]\n\tmov\tal,byte ptr es:[bx]\n\tret\t4", mod.BYTE)
    assert out[0] == "les di,dword ptr [bp+6]"


def test_operands_and_sums_use_indexed_brackets_and_single_sight(monkeypatch: pytest.MonkeyPatch) -> None:
    """`Operands`/`Sums` must resolve full-file brackets via O(1) `bracket_pairs`, not O(N) `closing` scans."""
    src = _synthetic_c(routines=30, macros=40)
    full_len = len(src)
    full_file_closing_calls = 0
    orig_closing = loops.closing

    def count_closing(text: str, start: int) -> int:
        nonlocal full_file_closing_calls
        if len(text) == full_len:
            full_file_closing_calls += 1
        return orig_closing(text, start)

    monkeypatch.setattr(operands, "closing", count_closing)
    monkeypatch.setattr(cases, "closing", count_closing)

    sight_calls = 0
    orig_sight = operands.Operands.sight

    def count_sight(self: operands.Operands, start: int, end: int) -> str:
        nonlocal sight_calls
        sight_calls += 1
        return orig_sight(self, start, end)

    monkeypatch.setattr(operands.Operands, "sight", count_sight)

    out_ops = operands.spell_operands(src)
    ops_sight = sight_calls
    sight_calls = 0
    out_sums = sums.spell_sums(src)
    sums_sight = sight_calls

    assert out_ops and out_sums
    assert full_file_closing_calls == 0
    # Passing `seen` across precedence levels keeps sight() at ~1,674 calls on this 30-routine fixture (vs ~4,900 without).
    assert ops_sight <= 1900
    assert sums_sight <= 1900


def test_types_expanded_fast_path_skips_allocation_without_macro_hits() -> None:
    """`Types.expanded` must return the original string object when no identifier is a macro."""
    src = _synthetic_c(routines=10, macros=80)
    t = cases.Types(src)
    assert len(t.macros_by_name) == 80
    expr = "Map[A][B] + SlotPtr->X"
    assert t.expanded(expr, len(src)) is expr


def test_sema_find_public_uses_precomputed_visibility_map(tmp_path: Path) -> None:
    """`Program.find_public` must resolve via the prebuilt per-unit visibility dict."""
    (tmp_path / "A.PAS").write_text("unit A; interface const K = 7; implementation end.\n", encoding="latin-1")
    (tmp_path / "B.PAS").write_text("unit B; interface uses A; const M = K + 1; implementation end.\n", encoding="latin-1")
    prog = sema.Program(tmp_path)
    assert "k" in prog._visible_public["b"]
    sym = prog.find_public("b", "k")
    assert sym is not None and sym.name == "K"


def test_asmopt_passes_stay_linear_on_multi_label_proc(monkeypatch: pytest.MonkeyPatch) -> None:
    """`rotate_loops` and `enclosing_frame_kept` must not scan O(labels * lines)."""
    # Active 2-level enclosing frame chain across 60 unreferenced labels exercises label lookup in enclosing_frame_kept.
    kept_lines: list[str] = [
        "\tenter\t8,0",
        "\tmov\tdi,word ptr [bp+4]",
        "\tmov\tdi,word ptr ss:[di+4]",
    ]
    for i in range(60):
        kept_lines.extend([
            f"@1@{i * 10}:",
            "\tmov\tax,word ptr ss:[di-2]",
            "\tmov\tword ptr [bp-2],ax",
        ])
    kept_lines.extend([
        "\tmov\tdi,word ptr [bp+4]",
        "\tmov\tdi,word ptr ss:[di+4]",
        "\tmov\tax,word ptr ss:[di-4]",
        "\tleave",
        "\tret\t4",
    ])

    escape_calls = 0
    orig_escape = re.escape

    def count_escape(pattern: str) -> str:
        nonlocal escape_calls
        escape_calls += 1
        return orig_escape(pattern)

    monkeypatch.setattr(re, "escape", count_escape)
    rewritten = asmopt.enclosing_frame_kept(kept_lines)
    assert rewritten.count("\tmov\tdi,word ptr [bp+4]") == 1
    assert escape_calls == 0

    # 60 non-rotatable labels + 2 rotatable `for (;;)` loops exercise rotate_loops' pre-indexed scan (via asmopt.parsed).
    rot_lines: list[str] = ["\tenter\t8,0"]
    for i in range(60):
        rot_lines.extend([
            f"@1@{i * 10}:",
            "\tmov\tax,word ptr [bp-2]",
            "\tinc\tax",
            "\tmov\tword ptr [bp-2],ax",
            "\tcmp\tax,10",
            f"\tjl\t@1@{i * 10}",
        ])
    for i in range(2):
        top, out_lbl = f"@2@{i * 2}", f"@2@{i * 2 + 1}"
        rot_lines.extend([
            f"{top}:",
            "\tmov\tax,word ptr [bp-4]",
            "\tcmp\tax,10",
            f"\tje\tshort {out_lbl}",
            "\tinc\tword ptr [bp-4]",
            f"\tjmp\tshort {top}",
            f"{out_lbl}:",
        ])
    rot_lines.extend(["\tleave", "\tret\t4"])

    parsed_calls = 0
    orig_parsed = asmopt.parsed

    def count_parsed(line: str):
        nonlocal parsed_calls
        parsed_calls += 1
        return orig_parsed(line)

    monkeypatch.setattr(asmopt, "parsed", count_parsed)
    rotated = asmopt.rotate_loops(rot_lines)
    assert rotated != rot_lines
    assert parsed_calls <= 6 * len(rot_lines)


def test_asmopt_main_resets_label_counters_across_inprocess_calls(tmp_path: Path) -> None:
    """Repeated in-process `asmopt.main` calls must produce identical output."""
    in_asm = tmp_path / "in.asm"
    out1 = tmp_path / "out1.asm"
    out2 = tmp_path / "out2.asm"
    src_c = tmp_path / "src.c"
    in_asm.write_text(
        "F\tproc\tfar\n\tcmp\tax,1\n\tjne\tshort @1@2\n\tpush\t11\n\tjmp\tshort @1@3\n"
        "@1@2:\n\tpush\t10\n@1@3:\n\tpush\t4\n\tcall\tfar ptr G\n\tleave\t\n\tret\t\nF\tendp\n"
    )
    src_c.write_text("void far pascal F(void);\n")
    assert asmopt.main([str(in_asm), str(out1), str(src_c)]) == 0
    assert asmopt.main([str(in_asm), str(out2), str(src_c)]) == 0
    assert out1.read_text() == out2.read_text()


def test_docs_images_declare_dimensions_and_lazy_load_off_tab_diagrams() -> None:
    """Static docs page must avoid CLS (explicit width/height) and defer off-tab SVGs."""
    html_path = Path(__file__).resolve().parent.parent / "docs" / "index.html"
    assert html_path.is_file()

    class ImgAudit(HTMLParser):
        def __init__(self) -> None:
            super().__init__()
            self.in_diagrams = False
            self.depth = 0
            self.imgs: list[tuple[bool, dict[str, str | None]]] = []

        def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
            ad = dict(attrs)
            if tag == "section" and ad.get("id") == "p-diagrams":
                self.in_diagrams = True
                self.depth = 1
            elif self.in_diagrams and tag == "section":
                self.depth += 1
            if tag == "img":
                self.imgs.append((self.in_diagrams, ad))

        def handle_endtag(self, tag: str) -> None:
            if self.in_diagrams and tag == "section":
                self.depth -= 1
                if self.depth == 0:
                    self.in_diagrams = False

    audit = ImgAudit()
    audit.feed(html_path.read_text(encoding="utf-8"))
    assert len(audit.imgs) >= 5
    for in_diagrams, attrs in audit.imgs:
        assert attrs.get("width") and attrs["width"].isdigit(), f"missing width on {attrs}"
        assert attrs.get("height") and attrs["height"].isdigit(), f"missing height on {attrs}"
        if in_diagrams:
            assert attrs.get("loading") == "lazy", f"off-tab diagram missing loading=lazy: {attrs}"
            assert attrs.get("decoding") == "async", f"off-tab diagram missing decoding=async: {attrs}"
