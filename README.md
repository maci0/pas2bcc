# pas2bcc

Byte-identical Pascal (Turbo/Borland Pascal, Delphi 1) to Borland C++ 3.1 converter and OMF/assembly lowering pipeline.

Extracted from [holidaydecomp](https://github.com/maci0/holidaydecomp).

## Pipeline

1. **Parse & analyze**: `pascal.py`, `sema.py`
2. **Translate Pascal to C89**: `translate.py`, `convert.py`
3. **C lowering passes**: `loops.py`, `cases.py`, `results.py`, `arms.py`, `locals.py`, `stores.py`, `operands.py`, `sums.py`, `based.py`, `objects.py`, `cells.py`
4. **Compile, optimize, assemble & patch OMF**: `c_build.py`, `asmopt.py`, `reach.py`, `delphify.py`, `omf.py`, `link.py`
5. **Verification & edition helpers**: `editions.py`, `callees.py`, `oracle.py`

## Tests

```sh
pytest
```
