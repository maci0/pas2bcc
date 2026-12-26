<p align="center">
  <img src="docs/assets/logo.svg" alt="pas2bcc: byte-identical Pascal to Borland C++ 3.1 and 16-bit OMF lowering pipeline" width="880">
</p>

<p align="center">
  <strong>Byte-identical Turbo/Borland Pascal &amp; Delphi 1 -> Borland C++ 3.1 lowering pipeline.</strong><br>
  Extracted from <a href="https://github.com/maci0/holidaydecomp">holidaydecomp</a>.
</p>

## Pipeline

### 1. Build & Verify (`pas2bcc-build`)

```mermaid
flowchart LR
    subgraph Inputs["Inputs"]
        CFG["pas2bcc.toml\n(config.py)"]
        PAS["Pascal Units\n.PAS / .INC / .DPR"]
        CSRC["C Sources\narea/name.c\n(sources.py)"]
        REF["Reference NE EXE\n(ne.py)"]
    end

    subgraph Lower["Compile & Lower"]
        FLAT["flatten + plain_types\n+ edition + place_texts\n(filler.py / editions.py)"]
        PASS["11 C Lowering Passes\n(spell_*)"]
        BCC["Borland C++ 3.1 -S\n(bcc-asm.sh)"]
        OPT["asmopt.py\nPeephole Rewriter"]
        WASM["Open Watcom wasm\n16-bit Assemble"]
        REACH["reach.py\nWiden Forward Jumps"]
        DELPH["delphify.py\nOMF Patch"]
    end

    subgraph Verify["Verify & Integrate"]
        CAL["callees.py\nReloc & Jump Table Check\n-> symbols.txt"]
        INT["DCC {$L} /\nfiller.py + link.py /\nsplice"]
        SHA["SHA-256 vs\nstatus.json"]
    end

    CFG --> FLAT
    CSRC --> FLAT
    PAS --> INT
    REF --> FLAT
    FLAT --> PASS --> BCC --> OPT --> WASM
    WASM -- "jmp > Delphi reach" --> REACH --> WASM
    WASM -- "converged" --> DELPH
    DELPH --> CAL
    REF --> CAL
    CAL --> INT --> SHA
```

### 2. Pascal -> C89 Conversion (`pas2bcc-convert`)

```mermaid
flowchart LR
    PAS["Pascal Tree\n.PAS / .DPR"] --> LEX["pascal.py\nLex & Parse"]
    LEX --> SEMA["sema.py\nTypes & Scopes"]
    ORA["oracle.py\nDCC Probe Cache"] <--> SEMA
    SEMA --> TR["translate.py\nPascal -> C89"]
    TR --> VEC["convert.py\nchoice_vectors()"]
    VEC --> PIPE["compile_unit()\nBCC -> asmopt -> wasm -> delphify"]
    PIPE --> CMP["omf.py\nMask Relocs & Far Calls\nvs Reference Segment"]
    CMP --> OUT["EXACT / diff / blocked"]
```

### 3. C Lowering Pass Order (`c_build.compile_unit`)

```mermaid
flowchart LR
    A["with_texts"] --> B["spell_objects"] --> C["spell_based"] --> D["spell_sums"]
    D --> E["spell_arms"] --> F["spell_results"] --> G["spell_locals"] --> H["spell_out"]
    H --> I["spell_cases"] --> J["spell_stores"] --> K["spell_operands"] --> L["spell_cells"]
    L --> M["32-char ident cap"]
```

### 4. NE Integration Modes

```mermaid
flowchart TD
    OBJ["OMF Object\n(delphify.py)"] --> Q1{"Unit suffix\n(no SPLICE)?"}
    Q1 -- "Yes" --> M1["{$L} Direct Link\nswap_unit() -> external + {$L}"]
    Q1 -- "No" --> Q2{"Top-level, filler-reachable,\nreloc records preserved?"}
    Q2 -- "Yes" --> M2["Filler + Reloc Link\nfill_unit() + link.py"]
    Q2 -- "No" --> M3["Raw Splice\nsplice() outside NE relocs"]
```

## Install & Checks

```sh
pip install -e ".[dev]"
ruff check .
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
- **Parse/Translate**: `pascal.py`, `sema.py`, `translate.py`, `convert.py`
- **C Lowering**: `objects.py`, `based.py`, `sums.py`, `arms.py`, `results.py`, `locals.py`, `loops.py`, `cases.py`, `stores.py`, `operands.py`, `cells.py`
- **Build/OMF**: `filler.py`, `c_build.py`, `asmopt.py`, `reach.py`, `delphify.py`, `omf.py`, `link.py`
- **Verify/Editions**: `editions.py`, `callees.py`, `oracle.py`
