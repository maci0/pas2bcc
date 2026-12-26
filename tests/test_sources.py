"""sources.py unit discovery on a temporary C source tree."""

from pathlib import Path

from pas2bcc.sources import c_sources, unit_of


def test_every_c_file_names_a_pascal_unit_once(tmp_path: Path):
    (tmp_path / "ui").mkdir()
    (tmp_path / "game").mkdir()
    ui_file = tmp_path / "ui" / "build_menu.c"
    game_file = tmp_path / "game" / "map_queries.c"
    ui_file.write_text("/* BAUMENU.PAS: build menu */\n")
    game_file.write_text("/* DUMMY.PAS: map queries */\n")

    sources = c_sources(tmp_path)
    assert sources == {"BAUMENU": ui_file, "DUMMY": game_file}


def test_a_header_names_no_unit(tmp_path: Path):
    header = tmp_path / "types.h"
    header.write_text("/* Shared types */\n")
    try:
        unit_of(header)
    except SystemExit as e:
        assert "first line must name its Pascal unit" in str(e)
    else:
        raise AssertionError("expected SystemExit")
