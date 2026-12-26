<p align="center">
  <img src="docs/assets/logo.svg" alt="pas2bcc — Byte-identical Pascal to Borland C++ 3.1 converter and 16-bit OMF lowering pipeline" width="880">
</p>

<p align="center">
  <strong>Byte-identical Turbo/Borland Pascal &amp; Delphi 1 → Borland C++ 3.1 lowering pipeline.</strong><br>
  Extracted from <a href="https://github.com/maci0/holidaydecomp">holidaydecomp</a>.
</p>

## How the Pipeline Works

### 1. Build & Verification Pipeline (`pas2bcc-build`)

Each unit `.c` file is flattened with its headers, lowered into Borland-friendly C89, compiled to `-S` assembly, rewritten to match Borland Pascal / Delphi 1 codegen, assembled through Open Watcom `wasm` in a forward-jump widening loop, patched to Delphi encodings, verified against NE relocations, and linked back into the executable.

```mermaid
flowchart LR
    subgraph Inputs["Project Inputs"]
        CFG["pas2bcc.toml\n(config.py)"]
        PAS["Pascal Units\n.PAS / .INC / .DPR"]
        CSRC["C Sources\narea/name.c\n(sources.py)"]
        REF["Reference NE EXE\n(ne.py / rebrew)"]
    end

    subgraph Lower["Compile & Lower per Unit"]
        FLAT["flatten + plain_types\n+ edition + place_texts\n(filler.py / editions.py)"]
        PASS["11 C Lowering Passes\n(spell_*)"]
        BCC["Borland C++ 3.1\n-S (bcc-asm.sh)"]
        OPT["asmopt.py\nPeephole Rewriter"]
        WASM["Open Watcom wasm\n16-bit Assemble"]
        REACH["reach.py\nWiden Forward Jumps"]
        DELPH["delphify.py\nLength-Preserving Patch"]
    end

    subgraph Verify["Verify & Integrate"]
        CAL["callees.py\nReloc & Jump Table Check\n-> symbols.txt"]
        INT["DCC {$L} Link /\nfiller.py + link.py /\nsplice"]
        SHA["SHA-256 Check\nvs status.json"]
    end

    CFG --> FLAT
    CSRC --> FLAT
    PAS --> INT
    REF --> FLAT
    FLAT --> PASS --> BCC --> OPT --> WASM
    WASM -- "short jmp > Delphi reach" --> REACH --> WASM
    WASM -- "converged" --> DELPH
    DELPH --> CAL
    REF --> CAL
    CAL --> INT --> SHA
```

### 2. Automatic Pascal → C89 Conversion (`pas2bcc-convert`)

For routines that do not yet have hand-maintained C, `convert.py` parses the Pascal tree, asks a Delphi 1 probe oracle about external VCL/WinTypes symbols, generates spelling variants across decision points, compiles each candidate through the same lowering pipeline, and keeps exact byte-masked matches.

```mermaid
flowchart LR
    PAS["Pascal Tree\n.PAS / .DPR"] --> LEX["pascal.py\nLexer & Parser"]
    LEX --> SEMA["sema.py\nTypes, Scopes & Layout"]
    ORA["oracle.py\nDCC Probe Cache"] <--> SEMA
    SEMA --> TR["translate.py\nPascal → C89 AST"]
    TR --> VEC["convert.py\nchoice_vectors()\nSpelling Variants"]
    VEC --> PIPE["compile_unit()\nBCC → asmopt → wasm → delphify"]
    PIPE --> CMP["omf.py\nMask Relocs & Far Calls\nvs Reference Segment"]
    CMP --> OUT["EXACT / diff / blocked"]
```

### 3. C Lowering Pass Order (`c_build.compile_unit`)

Before invoking Borland C++ 3.1, `compile_unit` transforms flattened C source in a fixed order and truncates identifiers to Borland's 32 significant characters:

```mermaid
flowchart LR
    A["with_texts"] --> B["spell_objects"] --> C["spell_based"] --> D["spell_sums"]
    D --> E["spell_arms"] --> F["spell_results"] --> G["spell_locals"] --> H["spell_out"]
    H --> I["spell_cases"] --> J["spell_stores"] --> K["spell_operands"] --> L["spell_cells"]
    L --> M["32-char ident cap"]
```

### 4. NE Executable Integration Modes

`c_build.py` places compiled C routines into the staged Delphi build using the lightest strategy that preserves exact segment layout and relocation records:

```mermaid
flowchart TD
    OBJ["Compiled OMF Object\n(delphify.py output)"] --> Q1{"Routine in unit suffix\n(without SPLICE)?"}
    Q1 -- "Yes" --> M1["{$L} Direct Link\nswap_unit() replaces body\nwith external + {$L}"]
    Q1 -- "No" --> Q2{"Top-level, reachable\nfrom BASM/Pascal filler,\nreloc records preserved?"}
    Q2 -- "Yes" --> M2["Filler + Relocation Link\nfill_unit() reserves exact size;\nlink.py patches bytes & chains"]
    Q2 -- "No" --> M3["Raw Splice\nsplice() overwrites bytes\noutside NE relocations"]
```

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

## Modules

1. **Config & sources**: `config.py`, `sources.py`, `ne.py`
2. **Parse & analyze**: `pascal.py`, `sema.py`
3. **Translate Pascal to C89**: `translate.py`, `convert.py`
4. **C lowering passes**: `objects.py`, `based.py`, `sums.py`, `arms.py`, `results.py`, `locals.py`, `loops.py`, `cases.py`, `stores.py`, `operands.py`, `cells.py`
5. **Compile, optimize, assemble & patch OMF**: `filler.py`, `c_build.py`, `asmopt.py`, `reach.py`, `delphify.py`, `omf.py`, `link.py`
6. **Verification & edition helpers**: `editions.py`, `callees.py`, `oracle.py`

## Checks

```sh
ruff check .
pytest
```
