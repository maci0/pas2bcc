# pas2bcc

Byte-identical Pascal (Turbo/Borland Pascal, Delphi 1) to Borland C++ 3.1 converter and OMF/assembly lowering pipeline.

Extracted from [holidaydecomp](https://github.com/maci0/holidaydecomp).

## Install

```sh
pip install -e ".[dev]"
```

For NE executable inspection, relocation verification, and EXE splicing/linking, install the optional `rebrew` extra:

```sh
pip install -e ".[rebrew,dev]"
```

## CLI Entry Points

- `pas2bcc-build` — compile, lower, assemble, patch, and verify units against a reference binary
- `pas2bcc-convert` — translate Pascal routines to C89 and search byte-identical spelling variants
- `pas2bcc-asmopt` — rewrite Borland C++ 3.1 `-S` assembly toward Delphi 1 code shape
- `pas2bcc-delphify` — apply length-preserving Delphi 1 encodings to 16-bit OMF objects
- `pas2bcc-callees` — verify calls, data references, and jump tables against NE relocations

## Configuration

Project paths, Docker tool images, targets, and editions are configured via `ProjectConfig` (`pas2bcc.config.load_config`), an optional `pas2bcc.toml` (top-level or `[tool.pas2bcc]`), or environment variables (`PAS2BCC_ROOT`, `PAS2BCC_ORIGINAL_EXE`, `PAS2BCC_BORLAND_IMAGE`, `PAS2BCC_WATCOM_IMAGE`, `PAS2BCC_DELPHI_IMAGE`). Root discovery checks `PAS2BCC_ROOT` first, then walks upward for `pas2bcc.toml` or `rebrew-project.toml`.

## Pipeline

1. **Config & sources**: `config.py`, `sources.py`, `ne.py`
2. **Parse & analyze**: `pascal.py`, `sema.py`
3. **Translate Pascal to C89**: `translate.py`, `convert.py`
4. **C lowering passes**: `loops.py`, `cases.py`, `results.py`, `arms.py`, `locals.py`, `stores.py`, `operands.py`, `sums.py`, `based.py`, `objects.py`, `cells.py`
5. **Compile, optimize, assemble & patch OMF**: `filler.py`, `c_build.py`, `asmopt.py`, `reach.py`, `delphify.py`, `omf.py`, `link.py`
6. **Verification & edition helpers**: `editions.py`, `callees.py`, `oracle.py`

## Checks

```sh
ruff check .
pytest
```
