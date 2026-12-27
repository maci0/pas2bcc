<p align="center">
  <img src="https://raw.githubusercontent.com/maci0/pas2bcc/main/docs/assets/logo.svg" alt="pas2bcc: byte-identical Pascal to Borland C++ 3.1 and 16-bit OMF lowering pipeline" width="880">
</p>

<p align="center">
  <strong>Byte-identical Turbo/Borland Pascal &amp; Delphi 1 -&gt; Borland C++ 3.1 lowering pipeline.</strong><br>
  Extracted from <a href="https://github.com/maci0/holidaydecomp">holidaydecomp</a> &middot;
  <a href="https://maci0.github.io/pas2bcc/">Project Site</a> (styled with <a href="https://maci0.github.io/win2kcss/">win2kcss</a>)
</p>

## Pipeline

### 1. Build & Verify (`pas2bcc-build`)

<p align="center">
  <img src="https://raw.githubusercontent.com/maci0/pas2bcc/main/docs/assets/diagram-build.svg" alt="Build and verification pipeline for pas2bcc-build" width="880">
</p>

### 2. Pascal -> C89 Conversion (`pas2bcc-convert`)

<p align="center">
  <img src="https://raw.githubusercontent.com/maci0/pas2bcc/main/docs/assets/diagram-convert.svg" alt="Automatic Pascal to C89 conversion and variant search pipeline" width="880">
</p>

### 3. C Lowering Pass Order (`c_build.compile_unit`)

<p align="center">
  <img src="https://raw.githubusercontent.com/maci0/pas2bcc/main/docs/assets/diagram-lowering.svg" alt="Fixed 13-step C lowering pass order before Borland C++ 3.1" width="880">
</p>

### 4. NE Executable Integration Modes

<p align="center">
  <img src="https://raw.githubusercontent.com/maci0/pas2bcc/main/docs/assets/diagram-integration.svg" alt="NE executable integration decision tree: direct link, filler link, or raw splice" width="880">
</p>

## Install & Checks

```sh
pip install -e ".[dev]"
ruff check .
shellcheck src/pas2bcc/*.sh
ty check src/pas2bcc
pytest
```

16-bit NE parsing, relocation verification, and EXE linking/splicing are built in (`pas2bcc.ne`); no `rebrew` dependency required.

## CLI

- `pas2bcc-build`: compile, lower, assemble, patch, and verify units against reference binary
- `pas2bcc-convert`: translate Pascal routines to C89 and search byte-identical variants
- `pas2bcc-asmopt`: rewrite Borland C++ 3.1 `-S` assembly toward Delphi 1 codegen
- `pas2bcc-delphify`: apply length-preserving Delphi 1 encodings to 16-bit OMF objects
- `pas2bcc-callees`: verify calls, data refs, and jump tables against NE relocations

## Configuration

Configured via `ProjectConfig` (`pas2bcc.config.load_config`), optional `pas2bcc.toml` (top-level or `[tool.pas2bcc]`), or env vars (`PAS2BCC_ROOT`, `PAS2BCC_ORIGINAL_EXE`, `PAS2BCC_BORLAND_IMAGE`, `PAS2BCC_WATCOM_IMAGE`, `PAS2BCC_DELPHI_IMAGE`). Root discovery checks `PAS2BCC_ROOT`, then walks upward for `pas2bcc.toml` or `rebrew-project.toml`.

## Modules

- **Config/NE**: `config.py`, `sources.py`, `ne.py`
- **Parse/Translate**: `pascal.py`, `sema.py`, `translate.py`, `intrinsics.py`, `vcl.py`, `convert.py`
- **C Lowering**: `objects.py`, `based.py`, `sums.py`, `arms.py`, `results.py`, `locals.py`, `loops.py`, `cases.py`, `stores.py`, `operands.py`, `cells.py`
- **Build/OMF**: `filler.py`, `c_build.py`, `asmopt.py`, `asmopt_pointers.py`, `asmopt_arith.py`, `asmopt_index.py`, `asmopt_flow.py`, `reach.py`, `delphify.py`, `omf.py`, `link.py`
- **Verify/Editions**: `editions.py`, `callees.py`, `oracle.py`
