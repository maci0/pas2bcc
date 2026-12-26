"""Translate a parsed Pascal routine into Borland C89 (`-ml -p` implicit far pascal/far pointers; `NEAR` for near).

Emits Delphi 1 shapes (`for` guard/bottom-test, `case` chains, `Result` local); raises `Unsupported` for
unhandled constructs so callers can tally blockers.
"""

from __future__ import annotations

import copy
import re
import zlib
from dataclasses import dataclass, field
from typing import Any, ClassVar

from pas2bcc.pascal import Header, Routine
from pas2bcc.editions import quoted
from pas2bcc.sema import (
    BOOLEAN,
    BUILTIN_CONSTS,
    BUILTINS,
    BYTE,
    CHAR,
    INTEGER,
    LONGINT,
    POINTER,
    STRING,
    WORD,
    Program,
    Symbol,
    Type,
    routine_scope,
    type_bounds,
)

LONG_RIGHT_FIRST = {"+": "LONG_SUM", "-": "LONG_DIFFERENCE", "*": "LONG_PRODUCT", "div": "LONG_QUOTIENT"}  # rtl.h
LONG_CONDITIONS = {">": ("LONG_GREATER", "!="), ">=": ("LONG_AT_LEAST", "!="), "<": ("LONG_LESS", "!="),
                   "<=": ("LONG_AT_MOST", "!="), "=": ("LONG_EQUAL", "!="), "<>": ("LONG_EQUAL", "==")}
C_KEYWORDS = frozenset("auto break case char const continue default do double else enum extern float for goto if "
                       "int long register return short signed sizeof static struct switch typedef union unsigned "
                       "void volatile while far near pascal cdecl huge interrupt asm".split())


class Unsupported(Exception):
    pass


@dataclass
class Output:
    externs: dict[str, str] = field(default_factory=dict)  # C name -> declaration
    structs: dict[str, str] = field(default_factory=dict)  # struct name -> definition, in dependency order
    struct_names: dict[int, str] = field(default_factory=dict)  # id(Type) -> its struct name
    types: list[Type] = field(default_factory=list)  # every type named, kept alive for struct_names
    variants: set[str] = field(default_factory=set)  # structs laid out as views (see define_struct)


def scalar(t: Type) -> str:
    if t.kind == "int":
        return {(1, False): "uint8_t", (1, True): "int8_t", (2, True): "int", (2, False): "uint16_t",
                (4, True): "int32_t", (4, False): "uint32_t"}[(t.size, t.signed)]
    if t.kind in ("bool", "char", "enum"):
        return {1: "uint8_t", 2: "uint16_t", 4: "uint32_t"}[t.size]
    raise Unsupported(f"type {t.kind}")


class Translator:
    def __init__(self, program: Program, unit: str, routine: Routine, out: Output, far_of,
                 choices: tuple[int, ...] = (), literal=None) -> None:
        """`choices`: option index per decision point (default 0); `literal`: string text -> CS offset or None."""
        self.p, self.unit, self.routine, self.out = program, unit, routine, out
        self.choices, self.points = choices, []
        self.far_of = far_of  # Symbol of a routine -> True when far
        self.scope = routine_scope(program, unit, routine)
        self.locals = {n for n, s in self.scope.items() if n not in program.scopes[unit] or s is not program.scopes[unit][n]}
        self.labels = 0
        self.negative_adds: list[int] = []  # constants n of `X + (-n)` (see asmopt.py)
        self.result_type: Type | None = None
        self.string_result: Type | None = None  # a string function's: stored through the Result parameter
        self.method_class: Type | None = None
        self.withs: list[tuple[str, Type]] = []  # open `with` records, innermost last: C lvalue and type
        self.literal = literal
        self.before: list[str] | None = None  # calls that build string temporaries ahead of the statement being translated
        self.strings = 0  # the string temporaries of that statement
        self.max_strings = 0  # high-water string temporaries, declared once at function scope like Delphi 1
        self.temps = 0  # compiler temporaries, each declared in the block that needs it: Delphi reuses the slots
        self.loop_targets: list[list[str | bool]] = []  # [break_stmt, continue_stmt, used_break]
        self.nested: set[str] = {d.header.name.lower() for d in routine.decls if isinstance(d, Routine)}

    def choose(self, options: int, kind: str) -> int:
        """Record a decision point `(options, kind)` in `self.points` and return the selected index (default 0)."""
        k = len(self.points)
        self.points.append((options, kind))
        return min(self.choices[k], options - 1) if k < len(self.choices) else 0

    # ---- types
    def ctype(self, t: Type, name: str = "") -> str:
        """A C declarator for name of type t."""
        space = f" {name}" if name else ""
        if t.kind in ("int", "bool", "char", "enum"):
            return f"{scalar(t)}{space}"
        if t.kind == "set" and t.size in (1, 2):  # a small set is its bit mask
            return f"{'uint8_t' if t.size == 1 else 'uint16_t'}{space}"
        if t.kind == "set":
            return f"uint8_t{space}[{t.size}]" if name and not name.startswith("*") else f"uint8_t{space}"
        if t.kind in ("string", "file"):  # a string's length byte and characters, a file's record
            return f"uint8_t{space}[{t.size}]" if name and not name.startswith("*") else f"uint8_t{space}"
        if t.kind == "pointer":
            if t.target is None or t.target.kind in ("untyped",) or t.name.lower() == "pointer":
                return f"void *{name}"
            if t.target.kind == "array" and t.target.size == 0:
                raise Unsupported("open array pointer")
            if t.target.kind == "array":  # a pointer to the first element (row): no >64K array type
                elem = t.target.target
                if elem is None:
                    raise Unsupported("open array pointer")
                return self.ctype(elem, f"*{name}" if elem.kind not in ("array", "string") else f"(*{name})")
            return self.ctype(t.target, f"*{name}")
        if t.kind in ("class", "external"):
            if t.kind == "class" and t.is_object:
                return f"struct {self.struct(t)}{space}"
            return f"void *{name}"
        if t.kind == "record":
            return f"struct {self.struct(t)}{space}"
        if t.kind == "array":  # indexed as [i - lo]
            if t.target is None:
                raise Unsupported("untyped array")
            return self.ctype(t.target, f"{name}[{t.hi - t.lo + 1}]")
        if t.kind == "real":
            if t.size == 6:
                self.out.externs["TReal"] = "typedef struct { uint16_t Low, Middle, High; } TReal;"
                return f"TReal{space}"
            c = {4: "float", 8: "double", 10: "long double"}.get(t.size)
            if c is not None:
                return f"{c}{space}"
        if t.kind == "proc":
            if t.of_object:
                self.out.externs["pas_TMethod"] = "struct pas_TMethod { void *Code; void *Self; };"
                return f"struct pas_TMethod{space}"
            return f"void *{name}"
        raise Unsupported(f"type {t.kind}")

    def raise_(self, what: str) -> str:
        raise Unsupported(what)

    def struct(self, t: Type) -> str:
        """Return (and define in `self.out`) the C struct name for `t`, numbering collisions."""
        self.out.types.append(t)  # keeps id(t) unique
        if id(t) in self.out.struct_names:
            return self.out.struct_names[id(t)]
        base = t.name or "AnonRec"
        name, n = base, 1
        while name in self.out.structs:
            n += 1
            name = f"{base}{n}"
        self.out.struct_names[id(t)] = name
        self.out.structs[name] = ""  # placeholder against recursion
        try:
            return self.define_struct(t, name)
        except Unsupported:
            del self.out.structs[name], self.out.struct_names[id(t)]
            raise

    def define_struct(self, t: Type, name: str) -> str:
        items = list(t.fields.items())
        if t.kind == "class" and t.is_object and t.vmt_offset is not None:
            items.append(("Vmt", (t.vmt_offset, WORD)))
        fields = sorted(items, key=lambda kv: (kv[1][0] if kv[1][0] is not None else -1))
        if any(off is not None and off < prev[0] + prev[1].size
               for (_, prev), (_, (off, _)) in zip(fields, fields[1:]) if prev[0] is not None):
            return self.define_variant(t, name, fields)
        members, offset, pad = [], 0, 0
        for fname, (off, ft) in fields:
            if off is None:
                raise Unsupported("class layout with an external parent")
            if off > offset:
                members.append(f"uint8_t Pad{pad}[{off - offset}];")
                pad += 1
            members.append(self.ctype(ft, self.field_name(fname, t)) + ";")
            offset = off + ft.size
        if t.size > offset:
            members.append(f"uint8_t Pad{pad}[{t.size - offset}];")
        del self.out.structs[name]
        self.out.structs[name] = f"struct {name} {{ {' '.join(members)} }};"
        return name

    def define_variant(self, t: Type, name: str, fields: list) -> str:
        """Define variant record as union `v` of offset-padded per-field structs (C89; accessed as `X.v.F.F`)."""
        if t.kind != "record":
            raise Unsupported("variant record")
        views = []
        for fname, (off, ft) in fields:
            c = self.field_name(fname, t)
            pad = f"uint8_t Pad[{off}]; " if off else ""
            views.append(f"struct {{ {pad}{self.ctype(ft, c)}; }} {c};")
        views.append(f"uint8_t Size[{t.size}];")
        del self.out.structs[name]
        self.out.structs[name] = f"struct {name} {{ union {{ {' '.join(views)} }} v; }};"
        self.out.variants.add(name)
        return name

    def field_name(self, key: str, t: Type) -> str:
        return key.capitalize() if key in C_KEYWORDS else key

    # ---- names
    def cname(self, s: Symbol) -> str:
        return s.name if s.name.lower() not in C_KEYWORDS else f"pas_{s.name}"

    def returns_string(self, header: Header, unit: str) -> bool:
        return header.kind == "function" and header.result is not None \
            and self.p.type_of(unit, header.result, self.p.scopes[unit]).kind == "string"

    def declare_routine(self, s: Symbol, cname: str, header: Header, self_type: Type | None = None,
                        enclosing: bool = False) -> None:
        if cname in self.out.externs:
            return
        params = self.c_params(header, s.unit, self_type, enclosing=enclosing)
        result = self.result_ctype(header, s.unit)
        tag = "/* STRING RESULT */ " if self.returns_string(header, s.unit) else ""
        tag += self.ref_tag(header, s.unit)
        far = False if enclosing else self.far_of(s)
        self.out.externs[cname] = f"{tag}extern {result} {'' if far else 'NEAR '}{cname}({params});"

    def ref_tag(self, header: Header, unit: str) -> str:
        """`/* REF ARGS n... */`: the pointer parameters that are references. Delphi passes one through ES:DI."""
        refs, at = [], 0
        for prm in header.params:
            t = self.p.type_of(unit, prm.type, self.p.scopes[unit]) if prm.type is not None else None
            for _ in prm.names:
                if self.param_decl(t, prm.mode, "X").find("*") < 0 and (t is None or t.kind not in ("pointer", "class")):
                    continue
                at += 1
                if t is None or prm.mode in ("var", "out") or t.kind not in ("pointer", "class"):
                    refs.append(at)
        return f"/* REF ARGS {' '.join(map(str, refs))} */ " if refs else ""

    def result_ctype(self, header: Header, unit: str) -> str:
        if header.kind == "constructor":
            return "void *"
        if header.kind in ("procedure", "destructor") or header.result is None:
            return "void"
        t = self.p.type_of(unit, header.result, self.p.scopes[unit])
        return "void" if t.kind == "string" else self.ctype(t)

    def c_params(self, header: Header, unit: str, self_type: Type | None, enclosing: bool = False) -> str:
        parts = ["uint8_t *Result"] if self.returns_string(header, unit) else []  # the caller's buffer
        for prm in header.params:
            t = self.p.type_of(unit, prm.type, self.p.scopes[unit]) if prm.type is not None else None
            for n in prm.names:
                if t is not None and t.kind == "array" and t.size == 0 and t.target is not None:
                    parts.append(self.ctype(t.target, f"*{n}"))
                    parts.append(f"int {n}_High")
                    continue
                copied = t is not None and t.kind == "string" and prm.mode not in ("var", "out", "const")
                parts.append(self.param_decl(t, prm.mode, f"{n}Arg" if copied else n))
        if self_type is not None:
            if header.kind == "constructor":
                parts.append("uint16_t Vmt" if self_type.is_object else "uint8_t Alloc")
            elif header.kind == "destructor":
                parts.append("uint16_t Outermost" if self_type.is_object else "uint8_t Free")
            parts.append("void *Self")
        if enclosing:
            parts.append("uint16_t Enclosing")
        return ", ".join(parts) or "void"

    def param_decl(self, t: Type | None, mode: str, name: str) -> str:
        if t is None:
            return f"void *{name}"
        if mode in ("var", "out") or mode == "const" and t.size > 4 or t.kind in ("record", "array", "string") and t.size > 4:
            if t.kind == "file":
                return f"void *{name}"
            return self.ctype(t, f"*{name}")
        if t.kind == "record":
            return self.ctype(t, name)
        if t.kind == "array":
            raise Unsupported("small array value parameter")
        if t.kind == "set" and t.size > 2:
            raise Unsupported(f"{t.kind} parameter")
        return self.ctype(t, name)

    def global_var(self, s: Symbol) -> str:
        name = self.cname(s)
        if s.absolute is not None:
            return self.alias(s)
        if s.type is None:
            raise Unsupported(f"untyped global {s.name}")
        if name not in self.out.externs:
            self.out.externs[name] = f"extern {self.ctype(s.type, 'NEAR ' + name)};"
        return name

    # ---- routine
    def translate(self) -> str:
        r, h = self.routine, self.routine.header
        rbody: Any = r.body
        if rbody is None or rbody[0] != "block":
            raise Unsupported("assembler routine")
        name = h.name.replace(".", "__")
        self_type = None
        if "." in h.name:
            self_type = self.scope["self"].type
            if h.kind in ("constructor", "destructor") and self_type is None:
                raise Unsupported(h.kind)
            self.method_class = self_type
        params = self.c_params(h, self.unit, self_type)
        result = self.result_ctype(h, self.unit)
        body: list[str] = []
        decls: list[str] = []
        body += self.string_copies(h, decls)
        if self.returns_string(h, self.unit):
            self.string_result = self.scope["result"].type
        elif h.result is not None:
            self.result_type = self.scope["result"].type
            assert self.result_type is not None
            decls.append(self.ctype(self.result_type, "Result") + ";")
        for d in r.decls:
            if isinstance(d, Routine):
                continue  # nested routine declared on demand with hidden Enclosing parameter
            decl: Any = d
            if decl[0] == "var":
                if decl[3] is not None:
                    continue  # an alias: each use names the variable it overlays (see alias)
                for n in decl[1]:
                    vtype = self.scope[n.lower()].type
                    assert vtype is not None
                    decls.append(self.ctype(vtype, n) + ";")
            elif decl[0] == "const" and decl[2] is not None:
                sym = self.scope[decl[1].lower()]
                if sym.type is None:
                    raise Unsupported("typed local constant")
                init = self.const_init(sym.type, decl[3])
                decls.append(f"static {self.ctype(sym.type, self.cname(sym))} = {init};")
            elif decl[0] == "label":
                pass
        stmt_lines = self.stmts(rbody[1])
        if h.kind == "constructor" and self_type is not None and self_type.is_object and self_type.vmt_offset is not None:
            self.out.externs["ObjectInit"] = "extern uint8_t ObjectInit(uint16_t VmtOffset);"
            inner = " ".join(stmt_lines) if stmt_lines else ""
            body.append(f"if (ObjectInit({self_type.vmt_offset})) {{ {inner} }}")
        else:
            body.extend(stmt_lines)
        for k in range(self.max_strings):
            decls.append(f"uint8_t Temp{k + 1}[256];")
        if h.kind == "constructor":
            body.append("return Self;")
        elif h.kind == "destructor" and self_type is not None and self_type.is_object and self_type.vmt_offset is not None:
            self.out.externs["ObjectDone"] = "extern void ObjectDone(uint16_t VmtOffset);"
            body.append(f"ObjectDone({self_type.vmt_offset});")
        elif self.result_type is not None:
            body.append("return Result;")
        far = h.far_switch or "." in h.name or "far" in h.directives or "export" in h.directives \
            or h.name.lower() in {x.name.lower() for x in self.p.units[self.unit].interface if isinstance(x, Header)}
        tag = f"/* ADD NEGATIVE {' '.join(map(str, self.negative_adds))} */\n" if self.negative_adds else ""
        if self.string_result is not None:
            tag = "/* STRING RESULT */\n" + tag
        text = tag + f"{result} {'' if far else 'NEAR '}{name}({params})\n{{ " + " ".join(decls)
        text += ("\n  " if decls else "") + "\n  ".join(body) + " }"
        return text

    def const_init(self, t: Type | None, node: Any) -> str:
        """Format a typed constant initializer as a C static initializer."""
        if t is None:
            raise Unsupported("typed local constant")
        if t.kind == "array" and isinstance(node, tuple) and node[0] == "arrconst":
            return "{ " + ", ".join(self.const_init(t.target, elem) for elem in node[1]) + " }"
        if t.kind == "string":
            v = self.p.fold(self.unit, node, self.scope)
            if isinstance(v, int) and node[0] == "str" and len(node[1]) == 1:
                v = node[1]
            if not isinstance(v, str) or len(v) > t.hi:
                raise Unsupported("typed local constant")
            raw = bytes([len(v)]) + v.encode("latin-1")
            return "{ " + ", ".join(str(b) for b in raw) + " }"
        if t.kind in ("int", "bool", "char", "enum"):
            v = self.p.fold(self.unit, node, self.scope)
            if not isinstance(v, int):
                raise Unsupported("typed local constant")
            return str(v) if -10 < v < 10 else hex(v) if v >= 0 else str(v)
        if t.kind == "real" and t.size in (4, 8, 10):
            v = self.p.fold(self.unit, node, self.scope)
            if not isinstance(v, (int, float)):
                raise Unsupported("typed local constant")
            return repr(float(v))
        if t.kind in ("pointer", "class", "external", "proc") and node == ("nil",):
            return "0"
        raise Unsupported("typed local constant")

    def string_copies(self, h: Header, decls: list[str]) -> list[str]:
        """Delphi copies a value `string` parameter into the frame: the C parameter is NameArg, the copy Name."""
        out = []
        for prm in h.params:
            if prm.type is None or prm.mode in ("var", "out", "const"):
                continue
            t = self.p.type_of(self.unit, prm.type, self.p.scopes[self.unit])
            if t.kind == "string":
                for n in prm.names:
                    if t.size != 256:
                        raise Unsupported("short string value parameter")
                    self.out.externs["StrParam"] = "extern void StrParam(uint8_t NEAR *Copy, uint8_t *Arg);"
                    decls.append(self.ctype(t, n) + ";")
                    out.append(f"StrParam({n}, {n}Arg);")
        return out

    # ---- strings
    RTL: ClassVar[dict[str, str]] = {"PStrLoad": "/* STRING RESULT */ extern void PStrLoad(uint8_t *Temp, uint8_t *Source);",
           "PStrCat": "/* STRING RESULT */ extern void PStrCat(uint8_t *Temp, uint8_t *Source);",
           "PStrStore": "/* REF ARGS */ extern void PStrStore(uint8_t *Source, uint8_t *Dest, uint8_t MaxLength);",
           "PStrDiffer": "/* REF ARGS */ extern uint8_t PStrDiffer(uint8_t *Left, uint8_t *Right);",
           "SysCharStr": "/* STRING RESULT */ extern void SysCharStr(uint8_t *Dest, uint8_t Ch);",
           "IntToStr": "/* STRING RESULT */ extern void IntToStr(uint8_t *Result, int32_t Value);"}

    def rtl(self, name: str) -> str:
        self.out.externs[name] = self.RTL[name]
        return name

    def emit_before(self, line: str) -> None:
        if self.before is None:
            raise Unsupported("string temporary in a loop condition")
        self.before.append(line)

    def string_temp(self) -> str:
        if self.before is None:
            raise Unsupported("string temporary in a loop condition")
        self.strings += 1
        return f"Temp{self.strings}"

    def terms(self, e: Any) -> list[Any]:
        return self.terms(e[2]) + self.terms(e[3]) if e[0] == "bin" and e[1] == "+" else [e]

    def literal_text(self, e: Any) -> str | None:
        """The string constant e is, by value or name."""
        value = self.p.fold(self.unit, e, self.scope) if e[0] in ("str", "name", "field") else None
        return e[1] if e[0] == "str" else value if isinstance(value, str) else None

    def string(self, e: Any) -> str:
        """e as a pointer to a string; a computed one is built in a temporary by calls in self.before."""
        constant = self.literal_text(e)
        if constant is not None:
            offset = self.literal(constant) if self.literal is not None else 0
            if offset is None:
                raise Unsupported("string literal not in the original")
            return f"CODE_TEXT({quoted(constant)})"
        parts = self.terms(e)
        if len(parts) > 1:
            first = self.string(parts[0])
            if first.startswith("Temp"):
                temp = first
            else:
                temp = self.string_temp()
                self.emit_before(f"{self.rtl('PStrLoad')}({temp}, {first});")
            for x in parts[1:]:
                text = self.string(x)
                self.emit_before(f"{self.rtl('PStrCat')}({temp}, {text});")
            return temp
        if e[0] == "call" and e[1] == ("name", "IntToStr") or e[0] == "call" and e[1][0] == "name" and e[1][1].lower() == "inttostr":
            temp = self.string_temp()
            text, t = self.expr(e[2][0], LONGINT)
            self.emit_before(f"{self.rtl('IntToStr')}({temp}, {text if t.size == 4 else f'(int32_t){self.paren(text)}'});")
            return temp
        text, t = self.expr(e, STRING)
        if t.kind == "char" or t.kind == "int" and e[0] == "str":
            temp = self.string_temp()
            self.emit_before(f"{self.rtl('SysCharStr')}({temp}, {text});")
            return temp
        if t.kind != "string":
            raise Unsupported(f"{t.kind} as a string")
        return text

    # ---- statements
    def stmts(self, stmts: list) -> list[str]:
        out = []
        for s, near in zip(stmts, zip([None, *stmts], [*stmts[1:], None])):
            lines = self.stmt(s)
            if self.zero_word(s) and any(self.zero_word(x) for x in near):
                # asmopt.py takes two constant word stores in a row for the halves of a LongInt
                lines = ["_AX = 0;", lines[0].replace(" = 0;", " = _AX;")]
            out.extend(lines)
        return out

    def zero_word(self, s: tuple | None) -> bool:
        """`Record.Field := 0` on a word."""
        if s is None or s[0] != "assign" or self.p.fold(self.unit, s[2], self.scope) != 0:
            return False
        saved = copy.deepcopy((self.out.structs, self.out.externs))
        try:
            text, t = self.lvalue(s[1])
        except Unsupported:
            return False
        finally:
            self.out.structs, self.out.externs = saved
        return t.kind == "int" and t.size == 2 and "." in text

    def block(self, s: Any) -> str:
        lines = self.stmt(s)
        return lines[0] if len(lines) == 1 else "{ " + " ".join(lines) + " }"

    def arm(self, s: Any) -> str:
        """block, an `if` braced: without an `else` it would take the next arm's."""
        text = self.block(s)
        return f"{{ {text} }}" if text.startswith("if ") else text

    def stmt(self, s: Any) -> list[str]:
        """s in C. String temporaries live in a block around the statement that needs them."""
        if s[0] not in ("assign", "expr", "if", "case"):
            return self.plain_stmt(s)
        saved, self.before, self.strings = (self.before, self.strings), [], 0
        lines = self.plain_stmt(s)
        before, n = self.before, self.strings
        self.before, self.strings = saved
        if not n:
            return lines
        self.max_strings = max(self.max_strings, n)
        return ["{ " + " ".join(before + lines) + " }"]

    def plain_stmt(self, s: Any) -> list[str]:
        kind = s[0]
        if kind == "block":
            inner = self.stmts(s[1])
            return ["{ " + " ".join(inner) + " }"] if inner else [";"]
        if kind == "assign":
            if (setter := self.vcl_assign(s[1], s[2])) is not None:
                return [setter]
            target, ttype = self.lvalue(s[1])
            if ttype.kind == "string":
                source = self.string(s[2])
                return [f"{self.rtl('PStrStore')}({source}, {target}, {ttype.hi});"]
            if ttype.kind == "proc" and not ttype.of_object and s[2][0] == "name":
                sym = self.lookup(s[2][1])
                if sym.kind == "routine":
                    routine = sym.value
                    header = routine.header if isinstance(routine, Routine) else routine
                    assert isinstance(header, Header)
                    cname = self.cname(sym)
                    self.declare_routine(sym, cname, header)
                    return [f"{target} = (void *){cname};"]
            if ttype.kind == "proc" and ttype.of_object:
                if (mp := self.method_ptr(s[2])) is not None:
                    code_ptr, self_ptr = mp
                    return [f"{target}.Code = (void *){code_ptr};", f"{target}.Self = {self_ptr};"]
                if s[2] == ("nil",):
                    return [f"{target}.Code = 0;", f"{target}.Self = 0;"]
            value, vtype = self.expr(s[2], ttype)
            if "[" in target and ttype.kind in ("int", "bool", "char", "enum") and ttype.size <= 2 \
                    and not isinstance(self.p.fold(self.unit, s[2], self.scope), int) and self.choose(2, "value") == 1:
                # Delphi evaluates the value before the target's address
                reg = ("_CL", "_CX") if "][" in target or "/" in target else ("_DL", "_DX")
                pin = reg[ttype.size - 1]
                if ttype.size == 1 and s[2][0] == "bin" and vtype.size == 2:  # computed as a word, stored as a byte
                    return [f"_AX = {value};", f"{pin} = _AL;", f"{target} = {pin};"]
                return [f"{pin} = {value};", f"{target} = {pin};"]
            return [f"{target} = {self.convert(value, vtype, ttype)};"]
        if kind == "expr":
            if s[1][0] == "name":
                low = s[1][1].lower()
                if low == "exit":
                    return ["return Result;" if self.result_type is not None else "return;"]
                if low == "break" and self.loop_targets:
                    self.loop_targets[-1][2] = True
                    return [str(self.loop_targets[-1][0])]
                if low == "continue" and self.loop_targets:
                    return [str(self.loop_targets[-1][1])]
            return [self.call_stmt(s[1])]
        if kind == "if":
            cond = self.cond(s[1])
            if self.choose(2, "if") == 1:  # Delphi's layout spelled out: inverted test, then-arm, jump over else-arm
                self.labels += 1
                n = self.labels
                then = self.block(s[2])
                if s[3] is None:
                    return [f"if (!({cond})) goto e{n};", then, f"e{n}: ;"]
                return [f"if (!({cond})) goto f{n};", then, f"goto e{n};", f"f{n}: {self.block(s[3])}", f"e{n}: ;"]
            text = f"if ({cond}) {self.block(s[2])}"
            if s[3] is not None:
                text += f" else {self.block(s[3])}"
            return [text]
        if kind == "while":
            saved, self.before = self.before, None
            cond = self.cond(s[1])
            self.before = saved
            self.loop_targets.append(["break;", "continue;", False])
            try:
                body = self.block(s[2])
            finally:
                self.loop_targets.pop()
            # Delphi tests at the top, a C while at the bottom
            return [f"for (;;) {{ if (!({cond})) break; {body} }}"]
        if kind == "repeat":
            self.loop_targets.append(["break;", "continue;", False])
            try:
                body = " ".join(self.stmts(s[1]))
            finally:
                self.loop_targets.pop()
            return [f"do {{ {body} }} while (!({self.cond(s[2])}));"]
        if kind == "for":
            return self.for_(s)
        if kind == "case":
            return self.case(s)
        if kind == "with":
            return self.with_(s)
        if kind == "try":
            return self.try_(s)
        if kind == "raise":
            if s[1] is None:
                self.out.externs["SysReRaise"] = "extern void SysReRaise(void);"
                return ["SysReRaise();"]
            exc, _ = self.expr(s[1], POINTER)
            self.out.externs["SysRaise"] = "extern void SysRaise(void *Except);"
            return [f"SysRaise({exc});"]
        if kind == "empty":
            return [";"]
        raise Unsupported(f"statement {kind}")

    def try_(self, s: tuple) -> list[str]:
        _, body, kind, handler = s
        self.out.externs["TryEnter"] = "extern void TryEnter(void);"
        if kind == "finally":
            self.out.externs["TryFinally"] = "extern void TryFinally(void);"
            self.out.externs["TryEnd"] = "extern void TryEnd(void);"
            return ["TryEnter();", "{ " + " ".join(self.stmts(body)) + " }", "TryFinally();",
                    "{ " + " ".join(self.stmts(handler)) + " }", "TryEnd();"]
        self.out.externs["TryExcept"] = "extern void TryExcept(void);"
        self.out.externs["TryHandled"] = "extern void TryHandled(void);"
        if any(isinstance(h, tuple) and h[0] in ("on", "else") for h in handler):
            self.out.externs["ExceptObject"] = "extern void *NEAR ExceptObject;"
            self.out.externs["TObject__InheritsFrom"] = "extern uint8_t TObject__InheritsFrom(void *Obj, void *Vmt);"
            clauses: list[str] = []
            for h in handler:
                if h[0] == "on":
                    _, var_name, exc_type, arm = h
                    tname = exc_type[1] if isinstance(exc_type, tuple) and exc_type[0] == "name" else str(exc_type)
                    vmt = f"{tname}_VMT"
                    self.out.externs[vmt] = f"extern uint8_t FAR CDECL {vmt}[];"
                    prefix = "else if" if clauses else "if"
                    if var_name:
                        etype = self.p.type_of(self.unit, exc_type, self.scope) if isinstance(exc_type, tuple) else BUILTINS["exception"]
                        key = var_name.lower()
                        prev_sym = self.scope.get(key)
                        prev_local = key in self.locals
                        self.scope[key] = Symbol("local", var_name, self.unit, type=etype)
                        self.locals.add(key)
                        try:
                            arm_stmts = self.stmt(arm)
                        finally:
                            if prev_sym is not None:
                                self.scope[key] = prev_sym
                            else:
                                self.scope.pop(key, None)
                            if not prev_local:
                                self.locals.discard(key)
                        clauses.append(f"{prefix} (TObject__InheritsFrom(ExceptObject, {vmt})) {{ void *{var_name} = ExceptObject; {' '.join(arm_stmts)} }}")
                    else:
                        clauses.append(f"{prefix} (TObject__InheritsFrom(ExceptObject, {vmt})) {self.block(arm)}")
                elif h[0] == "else":
                    clauses.append(f"else {{ {' '.join(self.stmts(h[1]))} }}")
            return ["TryEnter();", "{ " + " ".join(self.stmts(body)) + " }", "TryExcept();",
                    "{ " + " ".join(clauses) + " }", "TryHandled();"]
        return ["TryEnter();", "{ " + " ".join(self.stmts(body)) + " }", "TryExcept();",
                "{ " + " ".join(self.stmts(handler)) + " }", "TryHandled();"]

    def method_ptr(self, e: Any) -> tuple[str, str] | None:
        """Resolve a method reference (`Method` or `Obj.Method`) to `(Owner__Method, SelfExpr)`."""
        if e[0] == "name" and self.method_class is not None:
            key = e[1].lower()
            if key in self.method_class.methods:
                header, owner = self.method_class.methods[key]
                cname = f"{owner}__{header.name}"
                owner_unit = next((u for u, sc in self.p.scopes.items() if owner.lower() in sc and sc[owner.lower()].kind == "type"), self.unit)
                if cname not in self.out.externs:
                    params = self.c_params(header, owner_unit, self.method_class)
                    self.out.externs[cname] = f"extern {self.result_ctype(header, owner_unit)} {cname}({params});"
                return cname, "Self"
        if e[0] == "field":
            text, t = self.expr(e[1], None)
            key = e[2].lower()
            if t.kind == "class" and key in t.methods:
                header, owner = t.methods[key]
                cname = f"{owner}__{header.name}"
                owner_unit = next((u for u, sc in self.p.scopes.items() if owner.lower() in sc and sc[owner.lower()].kind == "type"), self.unit)
                if cname not in self.out.externs:
                    params = self.c_params(header, owner_unit, t)
                    self.out.externs[cname] = f"extern {self.result_ctype(header, owner_unit)} {cname}({params});"
                return cname, (self.address(text) if t.is_object and text != "Self" else text)
        return None

    def with_(self, s: tuple) -> list[str]:
        """Delphi keeps the address of a record reached through a pointer in a frame temporary; a named one it addresses."""
        _, subjects, body = s
        decls: list[str] = []
        out, opened = [], len(self.withs)
        for subject in subjects:
            text, t = self.expr(subject, None)
            if t.kind not in ("record", "external") and not (t.kind == "class" and (t.fields or t.methods)):
                raise Unsupported(f"with on {t.kind}")
            if t.kind == "record" and ("*" in text or "[" in text):
                self.temps += 1
                name = f"With{self.temps}"
                decls.append(f"struct {self.struct(t)} *{name};")
                out.append(f"{name} = {self.address(text)};")
                text = f"(*{name})"
            self.withs.append((text, t))
        out += self.stmts(body[1]) if body[0] == "block" else self.stmt(body)
        del self.withs[opened:]
        return ["{ " + " ".join(decls + out) + " }"]

    def for_(self, s: tuple) -> list[str]:
        _, var, a, direction, b, body = s
        v, vt = self.lvalue(var)
        start, st = self.expr(a, vt)
        bound = self.p.fold(self.unit, b, self.scope)
        first = self.p.fold(self.unit, a, self.scope)
        self.labels += 1
        n = self.labels
        step = "++" if direction == "to" else "--"
        if not isinstance(bound, int) or not isinstance(first, int):
            limit, lt = self.expr(b, vt)
            out = []
            if not isinstance(bound, int):  # Delphi evaluates the bound once, into a temporary
                self.temps += 1
                name = f"Last{self.temps}"
                if vt.size == 1 and b[0] == "bin" and lt.size == 2:
                    out, limit = [f"{self.ctype(vt, name)}; _AX = {limit}; {name} = _AL;"], name
                else:
                    out, limit = [f"{self.ctype(vt, name)}; {name} = {self.convert(limit, lt, vt)};"], name
            past = ">" if direction == "to" else "<"
            self.loop_targets.append([f"goto out{n};", f"goto next{n};", False])
            try:
                body_text = self.block(body)
            finally:
                self.loop_targets.pop()
            loop = out + [f"{v} = {start};", f"if ({v} {past} {limit}) goto out{n};", f"goto body{n};", f"next{n}: {v}{step};",
                          f"body{n}: {body_text}", f"if ({v} != {limit}) goto next{n};", f"out{n}: ;"]
            return ["{ " + " ".join(loop) + " }"]
        if (bound < first) if direction == "to" else (bound > first):
            return []
        frame: list[str | bool] = [f"goto out{n};", f"goto next{n};", False]
        self.loop_targets.append(frame)
        try:
            body_text = self.block(body)
        finally:
            self.loop_targets.pop()
        tail = [f"out{n}: ;"] if frame[2] else []
        return [f"{v} = {start}; goto body{n};", f"next{n}: {v}{step};",
                f"body{n}: {body_text}", f"if ({v} != {bound}) goto next{n};", *tail]

    def case(self, s: tuple) -> list[str]:
        """Three spellings: a C switch, an else-if chain on the selector, or one through AL/AX (Delphi loads
        the selector once)."""
        _, e, arms, other = s
        selector, st = self.expr(e, None)
        if st.size not in (1, 2, 4):
            raise Unsupported("case on a LongInt")
        wide_range = False
        for labels, _ in arms:
            for label in labels:
                if label[0] == "range":
                    lo, hi = (self.p.fold(self.unit, x, self.scope) for x in label[1:])
                    if not (isinstance(lo, int) and isinstance(hi, int) and 0 <= hi - lo < 32):
                        wide_range = True
        if st.size == 4:
            spelling = 1
        else:
            spelling = self.choose(3, "case")
            if spelling == 0 and wide_range:
                spelling = 1
        if spelling == 0:
            body = []
            for labels, arm in arms:
                for label in labels:
                    if label[0] != "range":
                        body.append(f"case {self.expr(label, st)[0]}:")
                        continue
                    lo, hi = (self.p.fold(self.unit, x, self.scope) for x in label[1:])
                    body += [f"case {v}:" for v in range(lo, hi + 1)]
                body.append(f"{self.block(arm)} break;")
            if other is not None:
                body.append(f"default: {self.block(other)} break;")
            return [f"switch ({selector}) {{ {' '.join(body)} }}"]
        pin = ("_AL" if st.size == 1 else "_AX") if spelling == 2 else None
        v = pin or selector
        out = [f"{pin} = {selector};"] if pin else []
        text = ""
        for k, (labels, arm) in enumerate(arms):
            tests = []
            for label in labels:
                if label[0] == "range":
                    tests.append(f"({v} >= {self.expr(label[1], st)[0]} && {v} <= {self.expr(label[2], st)[0]})")
                else:
                    tests.append(f"{v} == {self.expr(label, st)[0]}")
            text += f"{'else ' if k else ''}if ({' || '.join(tests)}) {self.arm(arm)} "
        if other is not None:
            text += f"else {self.arm(other)}"
        return out + [text.strip()]

    def call_stmt(self, e: Any) -> str:
        text, t = self.expr(e, None, statement=True)
        if not text.endswith((")", "++", "--")) and not any(op in text for op in (" = ", " += ", " -= ")):
            raise Unsupported("expression statement")
        return text + ";"

    # ---- expressions
    def lvalue(self, e: Any) -> tuple[str, Type]:
        res_type = self.result_type or self.string_result
        if e[0] == "name" and e[1].lower() == self.routine.header.name.rpartition(".")[2].lower() \
                and res_type is not None:
            return "Result", res_type
        text, t = self.expr(e, None, lvalue=True)
        return text, t

    def cond(self, e: Any) -> str:
        text, t = self.expr(e, BOOLEAN)
        return text

    def convert(self, text: str, src: Type, dst: Type) -> str:
        return text

    def lookup(self, name: str) -> Symbol:
        key = name.lower()
        if key in self.locals:
            return self.scope[key]
        if self.method_class is not None:
            if key in self.method_class.fields or key in self.method_class.methods \
                    or key in self.method_class.properties or self.vcl_has_member(self.method_class, key):
                return Symbol("member", name, self.unit)
        s = self.scope.get(key)
        if s is None:
            s = self.p.find_public(self.unit, key)
        if s is None and key in BUILTINS:
            return Symbol("type", name, self.unit, type=BUILTINS[key])
        if s is None and key in BUILTIN_CONSTS:
            val, typ = BUILTIN_CONSTS[key]
            return Symbol("const", name, self.unit, type=typ, value=("num", val))
        if s is None and key == "application":
            return Symbol("var", "Application", self.unit, type=BUILTINS["tapplication"])
        if s is None and key == "screen":
            return Symbol("var", "Screen", self.unit, type=BUILTINS["tscreen"])
        if s is None and self.p.oracle is not None:  # a constant of a VCL or Windows unit
            question = ("const", name)
            self.p.oracle.ask([question])
            value = self.p.oracle.get(question)
            if isinstance(value, int):
                return Symbol("const", name, self.unit, value=("num", value))
        if s is None:
            raise Unsupported(f"unknown name {name}")
        return s

    def in_with(self, name: str) -> tuple[str, Type] | None:
        """name as a field, property, or zero-arg method of the innermost open `with` record/class that has it."""
        key = name.lower()
        for text, t in reversed(self.withs):
            if key in t.fields:
                return self.field_of(text, t, name)
            if key in t.methods:
                base = self.address(text) if t.is_object and text != "Self" else text
                return self.method_call_on(base, t, name, [])
            if key in t.properties:
                return self.field_of(text, t, name)
            if t.kind in ("class", "external") and not t.is_object:
                if (vcl := self.vcl_member(text, t, key)) is not None:
                    return vcl
        return None

    def in_with_method(self, name: str, values: list) -> tuple[str, Type] | None:
        """Call a method of the innermost open `with` class/external that owns `name`."""
        key = name.lower()
        for text, t in reversed(self.withs):
            if t.kind == "class" and key in t.methods:
                base = self.address(text) if t.is_object and text != "Self" else text
                return self.method_call_on(base, t, name, values)
            if t.kind in ("class", "external") and not t.is_object:
                if (vcl := self.vcl_method(text, t, key, values)) is not None:
                    return vcl
        return None

    def expr(self, e: Any, want: Type | None, lvalue: bool = False, statement: bool = False) -> tuple[str, Type]:
        kind = e[0]
        if kind == "num":
            if isinstance(e[1], float):
                return repr(e[1]), BUILTINS["double"]
            v = e[1]
            return (str(v) if v < 10 else hex(v).upper().replace("0X", "0x")), (INTEGER if -32768 <= v <= 32767 else WORD if v <= 65535 else LONGINT)
        if kind == "str":
            if len(e[1]) == 1:
                return str(ord(e[1])), BOOLEAN.__class__("char", 1)
            return self.string(e), STRING
        if kind == "nil":
            return "0", Type("pointer", 4)
        if kind == "name":
            return self.name_expr(e[1], statement)
        if kind == "un":
            text, t = self.expr(e[2], want)
            if e[1] == "not" and e[2][0] == "bin" and e[2][1] == "in":
                if text.endswith("!= 0"):
                    return text.removesuffix("!= 0") + "== 0", t  # one test of the element's bit
                return f"!{self.paren(text)}", t
            if e[1] == "-":
                return f"-{self.paren(text)}", t
            if t.kind == "bool":
                return f"!{self.paren(text)}" if " && " in text or " || " in text else f"{self.paren(text)} == 0", t
            return f"~{self.paren(text)}", t
        if kind == "set":
            return self.set_literal(e[1], want)
        if kind == "bin":
            return self.binary(e)
        if kind == "call":
            return self.call(e, statement)
        if kind == "deref":
            text, t = self.expr(e[1], None)
            if t.kind != "pointer" or t.target is None:
                raise Unsupported("dereference of an untyped pointer")
            if t.target.kind == "string":
                return text, t.target
            if t.target.kind == "array":
                return text, t  # P^[i]: P points at the first element (see ctype)
            return f"(*{text})", t.target
        if kind == "index":
            text, t = self.expr(e[1], None)
            if t.kind == "pointer" and t.target is not None and t.target.kind == "array":
                t = t.target  # declared as a pointer to its first element, indexed directly
            indexes = []
            if t.kind == "string" and len(e[2]) == 1:
                i, _ = self.expr(e[2][0], INTEGER)
                return f"{text}[{i}]", Type("char", 1)
            for idx in e[2]:
                if t.kind != "array" or t.target is None:
                    raise Unsupported(f"index into {t.kind}")
                i, _ = self.expr(idx, INTEGER)
                if t.lo and not indexes and not i.lstrip("-").isdigit() and self.choose(2, "bound") == (t.lo > 0):
                    text = f"({text} - {t.lo})"  # Delphi folds the lower bound into the displacement
                elif t.lo:
                    i = f"{self.paren(i)} - {t.lo}"
                indexes.append(i)
                text, t = f"{text}[{i}]", t.target
            if len(indexes) == 2 and lvalue and not indexes[1].isalnum() and self.choose(2, "index") == 1:
                head = text[:-len(f"[{indexes[0]}][{indexes[1]}]")]
                text = f"{head}[(_DX = {indexes[1]}, {indexes[0]})][_DX]"
            scaled = t.size > 1 and t.kind not in ("string", "array", "set")  # Delphi forms the offset of the last index first
            pick = self.choose(3 if scaled else 2, "index") if len(indexes) == 2 and not lvalue else 0
            if pick == 2:
                return self.scaled_cell(e[1], text[:-len(f"[{indexes[0]}][{indexes[1]}]")], indexes, t), t
            if pick == 1:  # Delphi loads the last index into DX first
                head = text[:-len(f"[{indexes[0]}][{indexes[1]}]")]
                reg = "_BX" if "/" in indexes[0] + indexes[1] else "_DX"  # a division clobbers DX
                text = f"({reg} = {indexes[1]}, {head}[{indexes[0]}][{reg}])"
            return text, t
        if kind == "field":
            return self.field(e)
        if kind == "inherited":
            return self.inherited_call(e[1], [])
        if kind == "addr":
            if e[1][0] == "name" and self.in_with(e[1][1]) is None:
                sym = self.lookup(e[1][1])
                if sym.kind == "routine":
                    routine = sym.value
                    header = routine.header if isinstance(routine, Routine) else routine
                    assert isinstance(header, Header)
                    cname = self.cname(sym)
                    self.declare_routine(sym, cname, header)
                    return f"(void *){cname}", POINTER
            text, t = self.expr(e[1], None)
            if t.kind == "string":
                return text, Type("pointer", 4, target=t)
            return f"&{text}", Type("pointer", 4, target=t)
        raise Unsupported(f"expression {kind}")

    def paren(self, text: str) -> str:
        """text as one operand: bare when a name or number, or when its first `(` closes at its end."""
        if not text or text.replace("_", "").isalnum() or re.fullmatch(r"\d+\.\d+", text):
            return text
        depth = 0
        for close_at, c in enumerate(text):
            depth += (c == "(") - (c == ")")
            if depth == 0:
                return text if text.startswith("(") and close_at == len(text) - 1 else f"({text})"
        return f"({text})"

    def address(self, text: str) -> str:
        """The address of the lvalue text: the pointer itself for a dereference."""
        return text[2:-1] if text.startswith("(*") and self.paren(text) == text else f"&{text}"

    def set_literal(self, items: list, want: Type | None) -> tuple[str, Type]:
        """Fold a constant small set literal (elements 0..15) to its bitmask."""
        mask, hi = 0, -1
        for item in items:
            if item[0] == "range":
                lo_v = self.p.fold(self.unit, item[1], self.scope)
                hi_v = self.p.fold(self.unit, item[2], self.scope)
                if not isinstance(lo_v, int) or not isinstance(hi_v, int) or lo_v < 0 or hi_v >= 16:
                    raise Unsupported("expression set")
                if lo_v <= hi_v:
                    mask |= ((1 << (hi_v - lo_v + 1)) - 1) << lo_v
                    hi = max(hi, hi_v)
            else:
                v = self.p.fold(self.unit, item, self.scope)
                if not isinstance(v, int) or v < 0 or v >= 16:
                    raise Unsupported("expression set")
                mask |= 1 << v
                hi = max(hi, v)
        size = 2 if hi >= 8 or (want is not None and want.kind == "set" and want.size == 2) else 1
        text = str(mask) if mask < 10 else hex(mask).upper().replace("0X", "0x")
        return text, Type("set", size, lo=0, hi=size * 8 - 1)

    def binary(self, e: tuple) -> tuple[str, Type]:
        op = e[1]
        if op == "in":
            return self.member_of(e[2], e[3])
        if op in ("is", "as"):
            lhs, _ = self.expr(e[2], POINTER)
            rhs = e[3]
            cls: Type | None = None
            if rhs[0] == "name":
                key = rhs[1].lower()
                sym = self.scope.get(key) or self.p.find_public(self.unit, key)
                if sym is not None and sym.kind == "type":
                    cls = sym.type
                elif key in BUILTINS and BUILTINS[key].kind == "external":
                    cls = BUILTINS[key]
            if cls is None or cls.kind not in ("class", "external") or cls.is_object:
                raise Unsupported(f"operator {op}")
            vmt = f"{cls.name}_VMT"
            self.out.externs[vmt] = f"extern uint8_t FAR CDECL {vmt}[];"
            if op == "is":
                self.out.externs["TObject__InheritsFrom"] = "extern uint8_t TObject__InheritsFrom(void *Obj, void *Vmt);"
                return f"TObject__InheritsFrom({lhs}, {vmt})", BOOLEAN
            self.out.externs["TObject__AsClass"] = "extern void *TObject__AsClass(void *Obj, void *Vmt);"
            return f"TObject__AsClass({lhs}, {vmt})", cls
        lt_text, lt = self.expr(e[2], None)
        rt_text, rt = self.expr(e[3], lt)
        if op == "+" and (lt.kind == "string" or rt.kind == "string") \
                and lt.kind in ("string", "char") and rt.kind in ("string", "char"):
            if lt.kind == "char":
                lt_tmp = self.string_temp()
                self.emit_before(f"{self.rtl('SysCharStr')}({lt_tmp}, {lt_text});")
                lt_text = lt_tmp
            if rt.kind == "char":
                rt_tmp = self.string_temp()
                self.emit_before(f"{self.rtl('SysCharStr')}({rt_tmp}, {rt_text});")
                rt_text = rt_tmp
            if lt_text.startswith("Temp"):
                temp = lt_text
            else:
                temp = self.string_temp()
                self.emit_before(f"{self.rtl('PStrLoad')}({temp}, {lt_text});")
            self.emit_before(f"{self.rtl('PStrCat')}({temp}, {rt_text});")
            return temp, STRING
        if (lt.kind == "string" or rt.kind == "string") and op in ("=", "<>"):
            left = lt_text if lt.kind == "string" else self.string(e[2])
            right = rt_text if rt.kind == "string" else self.string(e[3])
            return f"{self.rtl('PStrDiffer')}({left}, {right}) {'==' if op == '=' else '!='} 0", BOOLEAN
        if op == "/" or lt.kind == "real" or rt.kind == "real":
            if lt.kind not in ("real", "int") or rt.kind not in ("real", "int"):
                raise Unsupported(f"{lt.kind} operands")
            if (lt.kind == "real" and lt.size == 6) or (rt.kind == "real" and rt.size == 6):
                raise Unsupported("real6 operands")
            cop = {"=": "==", "<>": "!=", "<": "<", ">": ">", "<=": "<=", ">=": ">=",
                   "+": "+", "-": "-", "*": "*", "/": "/"}.get(op)
            if cop is None:
                raise Unsupported(f"real operator {op}")
            if op == "/" and lt.kind == "int" and rt.kind == "int":
                lt_text = f"(double){self.paren(lt_text)}"
            return f"{self.paren(lt_text)} {cop} {self.paren(rt_text)}", (BOOLEAN if op in ("=", "<>", "<", ">", "<=", ">=") else BUILTINS["double"])
        if lt.kind == "set" and rt.kind == "set" and lt.size in (1, 2) and rt.size in (1, 2):
            res_t = lt if lt.size >= rt.size else rt
            if op == "+":
                return f"{self.paren(lt_text)} | {self.paren(rt_text)}", res_t
            if op == "*":
                return f"{self.paren(lt_text)} & {self.paren(rt_text)}", res_t
            if op == "-":
                return f"{self.paren(lt_text)} & ~{self.paren(rt_text)}", res_t
            if op in ("=", "<>"):
                return f"{self.paren(lt_text)} {'==' if op == '=' else '!='} {self.paren(rt_text)}", BOOLEAN
            if op == "<=":
                return f"({self.paren(lt_text)} & ~{self.paren(rt_text)}) == 0", BOOLEAN
            if op == ">=":
                return f"({self.paren(rt_text)} & ~{self.paren(lt_text)}) == 0", BOOLEAN
        if lt.kind in ("string", "set", "real") or rt.kind in ("string", "set", "real"):
            raise Unsupported(f"{lt.kind} operands")
        boolean = lt.kind == "bool" and op in ("and", "or", "xor")
        cop = {"=": "==", "<>": "!=", "<": "<", ">": ">", "<=": "<=", ">=": ">=", "+": "+", "-": "-", "*": "*",
               "div": "/", "mod": "%", "shl": "<<", "shr": ">>",
               "and": "&&" if boolean else "&", "or": "||" if boolean else "|", "xor": "^" if not boolean else "!="}[op]
        right = self.p.fold(self.unit, e[3], self.scope)
        if op == "+" and isinstance(right, int) and right < 0:
            self.negative_adds.append(-right)
        if op in ("=", "<>", "<", ">", "<=", ">="):
            if self.mixed(e, lt, rt):  # Delphi compares them as LongInts
                lt_text, rt_text, lt, rt = f"(int32_t){self.paren(lt_text)}", f"(int32_t){self.paren(rt_text)}", LONGINT, LONGINT
            t = BOOLEAN
        elif boolean:
            t = BOOLEAN
        else:
            if op in ("+", "-", "*", "div", "mod") and self.mixed(e, lt, rt):
                lt_text, rt_text, lt, rt = f"(int32_t){self.paren(lt_text)}", f"(int32_t){self.paren(rt_text)}", LONGINT, LONGINT
            t = lt if lt.size >= rt.size else rt
            if t.kind == "int" and t.size == 2 and op in ("+", "-") and self.has_constant_term(e[2]):
                # Delphi keeps each constant where it stands; Borland would fold or move it
                lt_text = f"{'(int)' if t.signed else ''}(_AX = {lt_text})"
        if op == "shr" and lt.kind == "int":  # Delphi's shift is logical, a promoted Byte's too
            size = max(lt.size, 2)
            text = f"({scalar(Type('int', size))}){self.paren(lt_text)} >> {self.paren(rt_text)}"
            return (f"({scalar(Type('int', size, signed=True))})({text})", INTEGER if size == 2 else LONGINT) if lt.signed or lt.size == 1 else (text, lt)
        if op == "mod" and isinstance(right, int) and right > 0 and right & (right - 1) == 0 and lt.kind == "int" \
                and lt.size == 2 and not lt.signed:  # Delphi divides where Borland masks
            return f"(_CX = {right}, {lt_text}) % _CX", t
        if not boolean and rt.kind in ("int", "bool", "char", "enum") and rt.size <= 2 and self.computed(e[3], rt, lt, cop) \
                and self.choose(2, "order") == 1:
            return self.right_first(lt_text, cop, rt_text, lt, rt), t
        if t.kind == "int" and t.size == 4 and op in LONG_RIGHT_FIRST and self.choose(2, "long") == 1:
            self.out.externs[LONG_RIGHT_FIRST[op]] = f"extern int32_t {LONG_RIGHT_FIRST[op]}(int32_t Right, int32_t Left);"
            rt_text, lt_text = (f"(uint16_t){self.paren(x)}" if xt.size == 1 and not xt.signed else x
                                for x, xt in ((rt_text, rt), (lt_text, lt)))
            return f"{LONG_RIGHT_FIRST[op]}({rt_text}, {lt_text})", t
        if op in LONG_CONDITIONS and 4 in (lt.size, rt.size) and lt.kind == rt.kind == "int" and re.search(r"\b[A-Za-z]\w*\(", rt_text) \
                and self.choose(2, "long") == 1:  # a call on the right goes first
            name, test = LONG_CONDITIONS[op]
            self.out.externs[name] = f"extern uint8_t {name}(int32_t Right, int32_t Left);"
            return f"{name}({rt_text}, {lt_text}) {test} 0", t
        return f"{self.paren(lt_text)} {cop} {self.paren(rt_text)}", t

    def member_of(self, element: Any, members: Any) -> tuple[str, Type]:
        """`element in members` for set literals and variables; Delphi masks constant elements in place."""
        if members[0] == "set":
            items = members[1]
            if not items:
                return "0", BOOLEAN
            el_text, el_t = self.expr(element, None)
            if "(" in el_text and len(items) > 1:
                if el_t.size > 2:
                    raise Unsupported("in a set expression")
                pin = "_AL" if el_t.size <= 1 else "_AX"
                prefix, v = f"{pin} = {el_text}, ", pin
            else:
                prefix, v = "", self.paren(el_text)
            tests = []
            for item in items:
                if item[0] == "range":
                    lo, _ = self.expr(item[1], el_t)
                    hi, _ = self.expr(item[2], el_t)
                    tests.append(f"({v} >= {self.paren(lo)} && {v} <= {self.paren(hi)})")
                else:
                    val, _ = self.expr(item, el_t)
                    tests.append(f"{v} == {self.paren(val)}")
            body = " || ".join(tests)
            return (f"({prefix}{body})" if prefix else f"({body})" if len(tests) > 1 else body), BOOLEAN
        s, t = self.expr(members, None)
        if t.kind != "set":
            raise Unsupported(f"in {t.kind}")
        if t.size > 2 and members[0] not in ("name", "field", "index", "deref"):
            raise Unsupported("in a set expression")
        k = self.p.fold(self.unit, element, self.scope)
        if isinstance(k, int):
            if t.size in (1, 2) and t.lo == 0:
                return f"({self.paren(s)} & {1 << k}) != 0", BOOLEAN
            byte = k // 8 - t.lo // 8
            return f"(((uint8_t *)&{s})[{byte}] & {1 << k % 8}) != 0", BOOLEAN
        text, _ = self.expr(element, None)
        if t.size == 1 and t.lo == 0:
            return f"((_CL = {text}, _CL) < 8 && (_AL = 1, _AL <<= _CL, {s} & _AL))", BOOLEAN
        if t.size == 2 and t.lo == 0:
            return f"((_CL = {text}, _CL) < 16 && (_AX = 1, _AX <<= _CL, {s} & _AX))", BOOLEAN
        if t.size <= 2 or t.lo >= 8:
            raise Unsupported("in a small set")
        self.out.externs["SysSetMask"] = "extern void CDECL SysSetMask(void);"
        return f"(_AL = {text}, _AH = 1, _DX = {t.size}, SysSetMask(), _BX = _DX, {s}[_BX] & _AL) != 0", BOOLEAN

    def mixed(self, e: tuple, lt: Type, rt: Type) -> bool:
        """An Integer and a Word operand; a constant both can hold takes the other's type."""
        return lt.kind == rt.kind == "int" and lt.size == rt.size == 2 and lt.signed != rt.signed and not any(
            isinstance(v := self.p.fold(self.unit, x, self.scope), int) and 0 <= v <= 32767 for x in e[2:4])

    def scaled_cell(self, table: tuple, head: str, indexes: list[str], t: Type) -> str:
        """head[Row][Column] with the column's byte offset formed first and held in DX, or in CX when the row needs DX."""
        reg = "_CX" if re.search(r"_D[XLH]\b|/|%", indexes[0]) else "_DX"
        offset = f"{reg} = {self.paren(indexes[1])} * {t.size}"
        while table[0] in ("field", "index"):
            table = table[1]
        if table[0] == "name" and self.in_with(table[1]) is None and self.lookup(table[1]).kind == "var":  # in the data segment
            return f"({offset}, *({self.ctype(t, 'NEAR *')})&((uint8_t NEAR *){head})[{self.paren(indexes[0])} * sizeof({head}[0]) + {reg}])"
        return f"({offset}, *({self.ctype(t, '*')})((uint8_t *){head}[{indexes[0]}] + {reg}))"

    def computed(self, e: Any, t: Type, other: Type, op: str) -> bool:
        """Operand e needs code of its own: it is not a constant, nor a variable the instruction can name."""
        if isinstance(self.p.fold(self.unit, e, self.scope), int):
            return False
        bytes_compared = t.size == other.size == 1 and op in ("==", "!=", "<", ">", "<=", ">=")
        if e[0] != "name" or t.size == 1 and not bytes_compared or e[1].lower() in ZERO_ARG_INTRINSICS:
            return True
        if self.in_with(e[1]) is not None:
            return False
        return self.lookup(e[1]).kind == "routine"

    def right_first(self, left: str, op: str, right: str, lt: Type, rt: Type) -> str:
        """Emit `left op right` evaluating `right` first into first free reg (DX/CX/SI; CX for divisor; left->CX if none free)."""
        def busy(text: str) -> set[str]:
            used = {r for r in ("DX", "CX", "SI") if re.search(rf"_{r[0]}[XLHI]\b", text)}
            used |= {"DX", "CX"} if "/" in text or "%" in text else {"DX"} if " * " in text else set()
            return used | ({"DX"} if re.search(r"\]\[(?!\d)", text) else set())  # a map column
        compare = {"==": "==", "!=": "!=", "<": ">", ">": "<", "<=": ">=", ">=": "<="}
        if lt.size == rt.size == 1 and op in ("==", "!=") and left.endswith(")") and right.endswith(")") and "[" not in left + right:
            return f"{self.paren(right)} {op} {self.paren(left)}"  # two calls
        free = [r for r in (("CX",) if op in ("/", "%") else ("DX", "CX", "SI")) if r not in busy(left)]
        if not free:
            if op not in ("+", "*", *compare) or "CX" in busy(right):
                return f"{self.paren(left)} {op} {self.paren(right)}"
            left, right, lt, rt, op, free = right, left, rt, lt, compare.get(op, op), ["CX"]
        if lt.size == rt.size == 1 and op in compare and free[0] != "SI":
            pin = value = f"_{free[0][0]}L"
        else:
            pin = f"_{free[0]}"
            unsigned = not lt.signed and lt.size == 2 or op == "*" and not (lt.signed and rt.signed)
            value = pin if unsigned else f"(int){pin}"
        return f"({pin} = {right}, {left}) {op} {value}"

    def has_constant_term(self, e: Any) -> bool:
        """e is a sum or difference with a constant term."""
        return e[0] == "bin" and e[1] in ("+", "-") and any(
            isinstance(self.p.fold(self.unit, x, self.scope), int) or self.has_constant_term(x) for x in e[2:4])

    def name_expr(self, name: str, statement: bool) -> tuple[str, Type]:
        low = name.lower()
        if low in ("true", "false"):
            return ("1" if low == "true" else "0"), BOOLEAN
        if (found := self.in_with(name)) is not None:
            return found
        try:
            s = self.lookup(name)
        except Unsupported:
            if low in ZERO_ARG_INTRINSICS:
                return INTRINSICS[low](self, [])
            raise
        if s.kind == "member":
            return self.member(("name", "Self"), name)
        if s.kind == "const":
            v = self.p.fold(s.unit, s.value, self.p.scopes[s.unit])
            if isinstance(v, float):
                return repr(v), BUILTINS["double"]
            if isinstance(v, str):
                return self.string(("str", v)), STRING
            if not isinstance(v, int):
                raise Unsupported("non-integer constant")
            is_char_const = s.type is None and isinstance(s.value, tuple) and s.value[0] == "str" and len(s.value[1]) == 1
            ctype = CHAR if is_char_const else (s.type if s.type is not None else WORD if 32767 < v <= 65535 else INTEGER)
            return (str(v) if -10 < v < 10 else hex(v) if v >= 0 else str(v)), ctype
        if s.kind == "routine":
            return self.call(("call", ("name", name), []), statement)
        if s.kind in ("param", "local") or name.lower() in self.locals and s.kind == "var":
            st = s.type
            if st is None:
                raise Unsupported(f"untyped name {name}")
            if s.kind == "param" and st.kind in ("string", "file"):
                return self.cname(s), st
            if s.kind == "param" and st.kind == "untyped":
                raise Unsupported("untyped parameter")
            if s.kind == "param" and st.kind == "array" and st.size == 0:
                return self.cname(s), st
            if s.kind == "param" and (s.mode in ("var", "out") or s.mode == "const" and st.size > 4
                                      or st.kind in ("record", "array") and st.size > 4):
                return f"(*{self.cname(s)})", st
            if s.absolute is not None:
                return self.alias(s), st
            return self.cname(s), st
        if s.kind == "var":
            if s.type is None:
                raise Unsupported(f"untyped var {name}")
            return self.global_var(s), s.type
        raise Unsupported(f"name of kind {s.kind}")

    def alias(self, s: Symbol) -> str:
        """`X: T absolute Y` as Y's storage read through T."""
        st = s.type
        if st is None:
            raise Unsupported(f"untyped alias {s.name}")
        if isinstance(s.absolute, tuple) and s.absolute[0] == "name":
            asym = self.scope.get(s.absolute[1].lower())
            if asym is not None and asym.kind == "param" and asym.type is not None and asym.type.kind == "untyped":
                return f"(*({self.ctype(st, '(*)')}){self.cname(asym)})"
        target, t = self.expr(s.absolute, None)
        if target.startswith("(*") and t.kind == st.kind and t.size == st.size:
            return target
        if st.kind == "pointer" and st.target is not None and target.isidentifier():
            struct = self.ctype(st, "NEAR *").replace(" ", "")  # one name per pointer type
            name = f"{target[:22]}_{zlib.crc32(struct.encode()) & 0xFFFFFF:06x}"
            self.out.externs[name] = f"extern {self.ctype(st, 'NEAR ' + name)};"
            return name
        return f"(*({self.ctype(st, '(*)')})&{self.paren(target)})"

    def field(self, e: tuple) -> tuple[str, Type]:
        base = e[1]
        if base[0] == "name" and base[1].lower() in self.p.public and base[1].lower() not in self.scope:
            s = self.p.public[base[1].lower()].get(e[2].lower())
            if s is None:
                raise Unsupported(f"unknown {base[1]}.{e[2]}")
            if s.kind == "routine":
                return self.call(("call", ("name", e[2]), []), False, symbol=s)
            return self.name_expr_symbol(s)
        if base[0] == "name" and base[1].lower() in ("system", "sysutils", "winprocs", "wintypes", "windows", "mmsystem", "dialogs") \
                and base[1].lower() not in self.scope:
            key = e[2].lower()
            if key in INTRINSICS:
                return INTRINSICS[key](self, [])
            if key in BUILTIN_CONSTS:
                val, typ = BUILTIN_CONSTS[key]
                return (str(val) if -10 < val < 10 else hex(val) if val >= 0 else str(val)), typ
        if (ctor := self.class_create_expr(base, e[2], [])) is not None:
            return ctor
        return self.member(base, e[2])

    def name_expr_symbol(self, s: Symbol) -> tuple[str, Type]:
        if s.kind == "var":
            if s.type is None:
                raise Unsupported(f"untyped var {s.name}")
            return self.global_var(s), s.type
        if s.kind == "const":
            v = self.p.fold(s.unit, s.value, self.p.scopes[s.unit])
            if isinstance(v, float):
                return repr(v), BUILTINS["double"]
            if isinstance(v, str):
                return self.string(("str", v)), STRING
            if not isinstance(v, int):
                raise Unsupported("non-integer constant")
            return str(v), s.type if s.type is not None else INTEGER
        raise Unsupported(f"qualified {s.kind}")

    def member(self, base: Any, name: str) -> tuple[str, Type]:
        if base == ("name", "Self"):
            if self.method_class is None:
                raise Unsupported("Self outside method")
            text, t = "Self", self.method_class
        else:
            text, t = self.expr(base, None)
        return self.field_of(text, t, name)

    def field_of(self, text: str, t: Type, name: str) -> tuple[str, Type]:
        key = name.lower()
        if t.kind == "record":
            if key not in t.fields:
                raise Unsupported(f"no field {name}")
            c = self.field_name(key, t)
            if self.struct(t) in self.out.variants:
                return f"{text}.v.{c}.{c}", t.fields[key][1]
            return f"{text}.{c}", t.fields[key][1]
        if t.kind == "pointer" and t.target is not None and t.target.kind == "record":
            raise Unsupported("implicit dereference")
        if t.kind in ("class", "external") and not t.is_object and key == "free":
            self.out.externs["TObject__Free"] = "extern void TObject__Free(void *Self);"
            return f"TObject__Free({text})", Type("void", 0)
        if t.kind == "class" and not t.is_object:
            if key in t.fields:
                off, ft = t.fields[key]
                if off is None:
                    raise Unsupported("field of a class with an external parent")
                sname = self.struct(t)
                return f"((struct {sname} *){text})->{self.field_name(key, t)}", ft
            if key in t.methods:
                return self.method_call_on(text, t, name, [])
            if (vcl := self.vcl_member(text, t, key)) is not None:
                return vcl
            if key in t.properties:
                _, spec, _ = t.properties[key]
                reader = spec.get("read")
                if isinstance(reader, str):
                    rkey = reader.lower()
                    if rkey in t.fields:
                        return self.field_of(text, t, reader)
                    if rkey in t.methods:
                        return self.method_call_on(text, t, reader, [])
            raise Unsupported(f"class member {name}")
        if t.kind == "external":
            if (vcl := self.vcl_member(text, t, key)) is not None:
                return vcl
            raise Unsupported(f"member of {t.kind}")
        if t.kind == "class" and t.is_object:
            if key in t.fields:
                sname = self.struct(t)
                if text == "Self":
                    return f"((struct {sname} *)Self)->{self.field_name(key, t)}", t.fields[key][1]
                return f"{text}.{self.field_name(key, t)}", t.fields[key][1]
            if key in t.methods:
                return self.method_call_on(self.address(text) if text != "Self" else text, t, name, [])
            raise Unsupported(f"object member {name}")
        raise Unsupported(f"member of {t.kind}")

    def vcl_chain(self, t: Type) -> set[str]:
        names: set[str] = set()
        cur: Type | None = t
        while cur is not None:
            if cur.name:
                names.add(cur.name.lower())
            if cur.kind != "class":
                break
            cur = cur.parent
        return names

    def vcl_has_member(self, t: Type, key: str) -> bool:
        chain = self.vcl_chain(t)
        if chain & {"tform", "tcontrol", "twincontrol", "timage", "tpanel", "tedit", "tbutton", "tlabel", "tspeedbutton"}:
            if key in ("left", "top", "width", "height", "visible", "enabled", "refresh", "hide", "show",
                       "bringtofront", "clientwidth", "clientheight", "focused", "repaint", "setfocus", "setbounds", "tag",
                       "caption", "text", "color", "cursor"):
                return True
            if key in ("close", "canvas", "windowstate") and "tform" in chain:
                return True
            if key in ("canvas", "picture", "stretch") and "timage" in chain:
                return True
        if "tbitmap" in chain and key in ("canvas", "width", "height", "loadfromfile", "assign"):
            return True
        if "tpicture" in chain and key in ("graphic", "width", "height", "loadfromfile", "assign"):
            return True
        if "ttimer" in chain and key in ("enabled", "interval", "tag"):
            return True
        if "tmediaplayer" in chain and key in ("open", "close", "play", "stop", "eject", "position", "length", "mode",
                                               "filename", "error", "deviceid", "displayrect", "tag"):
            return True
        return False

    def vcl_assign(self, lhs: Any, rhs: Any) -> str | None:
        """Emit VCL property setter calls matching `vcl.h` when assigning to known VCL properties."""
        saved = (
            list(self.before) if self.before is not None else None,
            self.strings,
            self.temps,
            dict(self.out.externs),
            dict(self.out.structs),
            dict(self.out.struct_names),
            len(self.out.types),
            set(self.out.variants),
        )

        def rollback() -> None:
            self.before, self.strings, self.temps = saved[0], saved[1], saved[2]
            self.out.externs, self.out.structs, self.out.struct_names = saved[3], saved[4], saved[5]
            del self.out.types[saved[6]:]
            self.out.variants = saved[7]

        text: str | None = None
        t: Type | None = None
        if lhs[0] == "field":
            base, attr = lhs[1], lhs[2].lower()
            try:
                if base == ("name", "Self"):
                    if self.method_class is None:
                        return None
                    text, t = "Self", self.method_class
                else:
                    text, t = self.expr(base, None)
            except Unsupported:
                rollback()
                return None
        elif lhs[0] == "name":
            attr = lhs[1].lower()
            if attr in self.locals:
                return None
            for wtext, wt in reversed(self.withs):
                if attr in wt.fields:
                    return None
                if wt.kind in ("class", "external") and not wt.is_object and self.vcl_has_member(wt, attr):
                    text, t = wtext, wt
                    break
            if text is None and self.method_class is not None \
                    and attr not in self.method_class.fields and self.vcl_has_member(self.method_class, attr):
                text, t = "Self", self.method_class
            if text is None or t is None:
                return None
        else:
            return None
        if t.kind not in ("class", "external") or t.is_object:
            rollback()
            return None
        chain = self.vcl_chain(t)
        if "tbitmap" in chain and attr in ("width", "height"):
            val, _ = self.expr(rhs, INTEGER)
            slot = "0x28" if attr == "width" else "0x24"
            return f"(*(void (**)(int, void *))(*(uint8_t **){self.paren(text)} + {slot}))({val}, {text});"
        if "tmediaplayer" in chain and attr == "displayrect":
            val, _ = self.expr(rhs, BUILTINS["trect"])
            self.out.externs["TMediaPlayer__SetDisplayRect"] = "extern void TMediaPlayer__SetDisplayRect(struct TRect *Value, void *Self);"
            return f"TMediaPlayer__SetDisplayRect({self.address(val)}, {text});"
        if "tapplication" in chain and attr == "onactivate":
            self.out.externs["pas_TMethod"] = "struct pas_TMethod { void *Code; void *Self; };"
            if rhs == ("nil",):
                return f"(*(struct pas_TMethod *)((uint8_t *){self.paren(text)} + 149)).Code = 0; (*(struct pas_TMethod *)((uint8_t *){self.paren(text)} + 149)).Self = 0;"
            if (mp := self.method_ptr(rhs)) is not None:
                code_ptr, self_ptr = mp
                return f"(*(struct pas_TMethod *)((uint8_t *){self.paren(text)} + 149)).Code = (void *){code_ptr}; (*(struct pas_TMethod *)((uint8_t *){self.paren(text)} + 149)).Self = {self_ptr};"
        if chain & {"tstrings", "tstringlist"}:
            if attr == "text":
                val = self.string(rhs)
                self.out.externs["TStrings__SetText"] = "extern void TStrings__SetText(uint8_t *Value, void *Self);"
                return f"TStrings__SetText({val}, {text});"
            if attr == "capacity":
                val, _ = self.expr(rhs, INTEGER)
                self.out.externs["TStringList__SetCapacity"] = "extern void TStringList__SetCapacity(int Value, void *Self);"
                return f"TStringList__SetCapacity({val}, {text});"
        if "ttimer" in chain and attr in ("enabled", "interval"):
            if attr == "enabled":
                val, _ = self.expr(rhs, BOOLEAN)
                self.out.externs["TTimer__SetEnabled"] = "extern void TTimer__SetEnabled(uint8_t Value, void *Self);"
                return f"TTimer__SetEnabled({val}, {text});"
            val, _ = self.expr(rhs, WORD)
            self.out.externs["TTimer__SetInterval"] = "extern void TTimer__SetInterval(uint16_t Value, void *Self);"
            return f"TTimer__SetInterval({val}, {text});"
        if "tscreen" in chain and attr == "cursor":
            val, _ = self.expr(rhs, INTEGER)
            self.out.externs["TScreen__SetCursor"] = "extern void TScreen__SetCursor(int Value, void *Self);"
            return f"TScreen__SetCursor({val}, {text});"
        if "timage" in chain and attr == "stretch":
            val, _ = self.expr(rhs, BOOLEAN)
            self.out.externs["TImage__SetStretch"] = "extern void TImage__SetStretch(uint8_t Value, void *Self);"
            return f"TImage__SetStretch({val}, {text});"
        if "tpicture" in chain and attr == "graphic":
            val, _ = self.expr(rhs, POINTER)
            self.out.externs["TPicture__SetGraphic"] = "extern void TPicture__SetGraphic(void *Value, void *Self);"
            return f"TPicture__SetGraphic({val}, {text});"
        if "tform" in chain and attr in ("visible", "clientwidth", "clientheight", "windowstate"):
            fn, ctype, want = {
                "visible": ("TForm__SetVisible", "uint8_t", BOOLEAN),
                "clientwidth": ("TForm__SetClientWidth", "int", INTEGER),
                "clientheight": ("TForm__SetClientHeight", "int", INTEGER),
                "windowstate": ("TForm__SetWindowState", "uint8_t", BYTE),
            }[attr]
            val, _ = self.expr(rhs, want)
            self.out.externs[fn] = f"extern void {fn}({ctype} Value, void *Self);"
            return f"{fn}({val}, {text});"
        if chain & {"tform", "tcontrol", "twincontrol", "timage", "tpanel", "tedit", "tbutton", "tlabel", "tspeedbutton"}:
            if attr in ("left", "top", "width", "height", "clientwidth", "clientheight", "color", "cursor", "enabled", "visible"):
                fn, ctype, want = {
                    "left": ("TControl__SetLeft", "int", INTEGER),
                    "top": ("TControl__SetTop", "int", INTEGER),
                    "width": ("TControl__SetWidth", "int", INTEGER),
                    "height": ("TControl__SetHeight", "int", INTEGER),
                    "clientwidth": ("TControl__SetClientWidth", "int", INTEGER),
                    "clientheight": ("TControl__SetClientHeight", "int", INTEGER),
                    "color": ("TControl__SetColor", "uint32_t", LONGINT),
                    "cursor": ("TControl__SetCursor", "int", INTEGER),
                    "enabled": ("TControl__SetEnabled", "uint8_t", BOOLEAN),
                    "visible": ("TControl__SetVisible", "uint8_t", BOOLEAN),
                }[attr]
                val, _ = self.expr(rhs, want)
                self.out.externs[fn] = f"extern void {fn}({ctype} Value, void *Self);"
                return f"{fn}({val}, {text});"
            if attr in ("caption", "text"):
                val = self.string(rhs)
                self.out.externs["TControl__SetText"] = "extern void TControl__SetText(uint8_t *Value, void *Self);"
                return f"TControl__SetText({val}, {text});"
        rollback()
        return None

    def vcl_member(self, text: str, t: Type, key: str) -> tuple[str, Type] | None:
        """Exact Delphi 1 VCL fields and zero-arg methods matching `vcl.h`."""
        chain = self.vcl_chain(t)
        if "tbitmap" in chain:
            if key == "canvas":
                self.out.externs["TBitmap__GetCanvas"] = "extern void *TBitmap__GetCanvas(void *Self);"
                return f"TBitmap__GetCanvas({text})", BUILTINS["tcanvas"]
            if key == "width":
                return f"(*(int (**)(void *))(*(uint8_t **){self.paren(text)} + 0x1C))({text})", INTEGER
            if key == "height":
                return f"(*(int (**)(void *))(*(uint8_t **){self.paren(text)} + 0x18))({text})", INTEGER
        if "tcanvas" in chain and key == "handle":
            self.out.externs["TCanvas__GetHandle"] = "extern uint16_t TCanvas__GetHandle(void *Self);"
            return f"TCanvas__GetHandle({text})", WORD
        if "tpicture" in chain:
            if key == "graphic":
                return f"(*(void **)((uint8_t *){self.paren(text)} + 4))", BUILTINS["tbitmap"]
            if key == "width":
                self.out.externs["TPicture__GetWidth"] = "extern int TPicture__GetWidth(void *Self);"
                return f"TPicture__GetWidth({text})", INTEGER
            if key == "height":
                self.out.externs["TPicture__GetHeight"] = "extern int TPicture__GetHeight(void *Self);"
                return f"TPicture__GetHeight({text})", INTEGER
        if "tapplication" in chain:
            if key in ("minimize", "restore", "processmessages", "terminate"):
                fn = {"minimize": "TApplication__Minimize", "restore": "TApplication__Restore",
                      "processmessages": "TApplication__ProcessMessages", "terminate": "TApplication__Terminate"}[key]
                self.out.externs[fn] = f"extern void {fn}(void *Self);"
                return f"{fn}({text})", Type("void", 0)
            if key == "title":
                self.out.externs["TApplication__GetTitle"] = "/* STRING RESULT */ extern void TApplication__GetTitle(uint8_t *Result, void *Self);"
                temp = self.string_temp()
                self.emit_before(f"TApplication__GetTitle({temp}, {text});")
                return temp, STRING
        if chain & {"tstrings", "tstringlist"}:
            if key == "count":
                self.out.externs["TStrings__GetCount"] = "extern int TStrings__GetCount(void *Self);"
                return f"TStrings__GetCount({text})", INTEGER
            if key == "clear":
                self.out.externs["TStrings__Clear"] = "extern void TStrings__Clear(void *Self);"
                return f"TStrings__Clear({text})", Type("void", 0)
            if key == "capacity":
                self.out.externs["TStringList__GetCapacity"] = "extern int TStringList__GetCapacity(void *Self);"
                return f"TStringList__GetCapacity({text})", INTEGER
            if key == "text":
                self.out.externs["TStrings__GetText"] = "/* STRING RESULT */ extern void TStrings__GetText(uint8_t *Result, void *Self);"
                temp = self.string_temp()
                self.emit_before(f"TStrings__GetText({temp}, {text});")
                return temp, STRING
        if "tlist" in chain:
            if key == "count":
                self.out.externs["TList__GetCount"] = "extern int TList__GetCount(void *Self);"
                return f"TList__GetCount({text})", INTEGER
            if key == "clear":
                self.out.externs["TList__Clear"] = "extern void TList__Clear(void *Self);"
                return f"TList__Clear({text})", Type("void", 0)
        if "tscreen" in chain:
            if key == "width":
                self.out.externs["TScreen__GetWidth"] = "extern int TScreen__GetWidth(void *Self);"
                return f"TScreen__GetWidth({text})", INTEGER
            if key == "height":
                self.out.externs["TScreen__GetHeight"] = "extern int TScreen__GetHeight(void *Self);"
                return f"TScreen__GetHeight({text})", INTEGER
        if chain & {"tform", "tcontrol", "twincontrol", "timage", "tpanel", "tedit", "tbutton", "tlabel", "tspeedbutton"}:
            if key in ("left", "top", "width", "height"):
                off = {"left": 0x1E, "top": 0x20, "width": 0x22, "height": 0x24}[key]
                return f"(*(int *)((uint8_t *){self.paren(text)} + {hex(off)}))", INTEGER
            if key in ("visible", "enabled"):
                off = 0x29 if key == "visible" else 0x2A
                return f"(((uint8_t *){self.paren(text)})[{hex(off)}])", BOOLEAN
            if key == "clientwidth":
                self.out.externs["TControl__GetClientWidth"] = "extern int TControl__GetClientWidth(void *Self);"
                return f"TControl__GetClientWidth({text})", INTEGER
            if key == "clientheight":
                self.out.externs["TControl__GetClientHeight"] = "extern int TControl__GetClientHeight(void *Self);"
                return f"TControl__GetClientHeight({text})", INTEGER
            if key == "focused":
                self.out.externs["TWinControl__Focused"] = "extern uint8_t TWinControl__Focused(void *Self);"
                return f"TWinControl__Focused({text})", BOOLEAN
            if key in ("refresh", "hide", "show", "bringtofront"):
                is_form = "tform" in chain
                fn = {"refresh": "TControl__Refresh", "hide": "TForm__Hide" if is_form else "TControl__Hide",
                      "show": "TForm__Show" if is_form else "TControl__Show",
                      "bringtofront": "TControl__BringToFront"}[key]
                self.out.externs[fn] = f"extern void {fn}(void *Self);"
                return f"{fn}({text})", Type("void", 0)
            if key == "repaint":
                return f"(*(void (**)(void *))(*(uint8_t **){self.paren(text)} + 0x48))({text})", Type("void", 0)
            if key == "setfocus":
                return f"(*(void (**)(void *))(*(uint8_t **){self.paren(text)} + 0x78))({text})", Type("void", 0)
            if key == "close" and "tform" in chain:
                self.out.externs["TForm__Close"] = "extern void TForm__Close(void *Self);"
                return f"TForm__Close({text})", Type("void", 0)
            if key == "canvas" and "timage" in chain:
                self.out.externs["TImage__GetCanvas"] = "extern void *TImage__GetCanvas(void *Self);"
                return f"TImage__GetCanvas({text})", BUILTINS["tcanvas"]
            if key == "canvas" and "tform" in chain:
                self.out.externs["TForm__GetCanvas"] = "extern void *TForm__GetCanvas(void *Self);"
                return f"TForm__GetCanvas({text})", BUILTINS["tcanvas"]
            if key == "picture" and "timage" in chain:
                return f"(*(void **)((uint8_t *){self.paren(text)} + 0x8E))", BUILTINS["tpicture"]
        if chain & {"tcomponent", "ttimer", "tform", "tcontrol", "twincontrol", "timage", "tpanel", "tedit", "tmediaplayer"}:
            if key == "tag":
                return f"(*(int32_t *)((uint8_t *){self.paren(text)} + 0xC))", LONGINT
        if "ttimer" in chain:
            if key == "enabled":
                return f"(((uint8_t *){self.paren(text)})[0x1A])", BOOLEAN
            if key == "interval":
                return f"(*(uint16_t *)((uint8_t *){self.paren(text)} + 0x1C))", WORD
        if "tmediaplayer" in chain:
            if key in ("open", "close", "play", "stop", "eject"):
                fn = f"TMediaPlayer__{key.capitalize()}"
                self.out.externs[fn] = f"extern void {fn}(void *Self);"
                return f"{fn}({text})", Type("void", 0)
            if key == "position":
                self.out.externs["TMediaPlayer__GetPosition"] = "extern int32_t TMediaPlayer__GetPosition(void *Self);"
                return f"TMediaPlayer__GetPosition({text})", LONGINT
            if key == "length":
                self.out.externs["TMediaPlayer__GetLength"] = "extern int32_t TMediaPlayer__GetLength(void *Self);"
                return f"TMediaPlayer__GetLength({text})", LONGINT
            if key == "mode":
                self.out.externs["TMediaPlayer__GetMode"] = "extern uint8_t TMediaPlayer__GetMode(void *Self);"
                return f"TMediaPlayer__GetMode({text})", BYTE
            if key == "filename":
                return f"((uint8_t *){self.paren(text)} + 0x1CB)", STRING
            if key == "error":
                return f"(*(int32_t *)((uint8_t *){self.paren(text)} + 0x1BE))", LONGINT
            if key == "deviceid":
                return f"(*(uint16_t *)((uint8_t *){self.paren(text)} + 0x1AF))", WORD
        return None

    def class_create_expr(self, base: Any, method: str, values: list) -> tuple[str, Type] | None:
        """Translate `TClass.Create(...)` or `Unit.TClass.Create(...)` class constructor calls."""
        if method.lower() != "create":
            return None
        cls: Type | None = None
        if base[0] == "field" and base[1][0] == "name" and base[1][1].lower() in self.p.public \
                and base[1][1].lower() not in self.scope:
            sym = self.p.public[base[1][1].lower()].get(base[2].lower())
            if sym is not None and sym.kind == "type":
                cls = sym.type
        elif base[0] == "name":
            key = base[1].lower()
            sym = self.scope.get(key) or self.p.find_public(self.unit, key)
            if sym is not None and sym.kind == "type":
                cls = sym.type
            elif sym is None and key in BUILTINS and BUILTINS[key].kind == "external":
                cls = BUILTINS[key]
        if cls is None or cls.kind not in ("class", "external") or cls.is_object:
            return None
        cname = cls.name
        vmt = f"{cname}_VMT"
        self.out.externs[vmt] = f"extern uint8_t FAR CDECL {vmt}[];"
        if cname.lower() == "tbitmap" and not values:
            self.out.externs["TBitmap__Create"] = "extern void *TBitmap__Create(uint8_t Alloc, void *Vmt);"
            return f"TBitmap__Create((_AL = 1, _AL), {vmt})", cls
        if "tform" in self.vcl_chain(cls) and len(values) == 1:
            owner, _ = self.expr(values[0], POINTER)
            self.out.externs["TForm__Create"] = "/* VALUE ARGS */ extern void *TForm__Create(TObject Owner, uint8_t Alloc, void *Vmt);"
            return f"TForm__Create({owner}, (_AL = 1, _AL), {vmt})", cls
        if "create" in cls.methods:
            header, owner = cls.methods["create"]
            owner_unit = next((u for u, sc in self.p.scopes.items() if owner.lower() in sc and sc[owner.lower()].kind == "type"), self.unit)
            fn = f"{owner}__{header.name}"
            if fn not in self.out.externs:
                params = self.c_params(header, owner_unit, cls)
                self.out.externs[fn] = f"extern void *{fn}({params});"
            args = self.args(header, owner_unit, values)
            return f"{fn}({', '.join([*args, '(_AL = 1, _AL)', vmt])})", cls
        if not values:
            self.out.externs["TObject__Create"] = "extern void *TObject__Create(uint8_t Alloc, void *Vmt);"
            return f"TObject__Create((_AL = 1, _AL), {vmt})", cls
        return None

    def call(self, e: tuple, statement: bool, symbol: Symbol | None = None) -> tuple[str, Type]:
        fn = e[1]
        if symbol is None:
            if fn[0] == "inherited":
                return self.inherited_call(fn[1], e[2])
            if fn[0] == "field":
                base = fn[1]
                if base[0] == "name" and base[1].lower() in self.p.public and base[1].lower() not in self.scope:  # Unit.Name(...)
                    s = self.p.public[base[1].lower()].get(fn[2].lower())
                    if s is None:
                        raise Unsupported(f"unknown {base[1]}.{fn[2]}")
                    if s.kind == "type":
                        if s.type is None:
                            raise Unsupported("bad typecast")
                        return self.cast(s.type, e[2])
                    return self.call(e, statement, symbol=s)
                if base[0] == "name" and base[1].lower() in ("system", "sysutils", "winprocs", "wintypes", "windows", "mmsystem", "dialogs") \
                        and base[1].lower() not in self.scope and fn[2].lower() in INTRINSICS:
                    return INTRINSICS[fn[2].lower()](self, e[2])
                if (ctor := self.class_create_expr(base, fn[2], e[2])) is not None:
                    return ctor
                return self.method_call(fn, e[2])
            if fn[0] != "name":
                raise Unsupported("call through an expression")
            low = fn[1].lower()
            if low in INTRINSICS:
                return INTRINSICS[low](self, e[2])
            if (wm := self.in_with_method(fn[1], e[2])) is not None:
                return wm
            s = self.lookup(fn[1])
            if s.kind == "type":
                if s.type is None:
                    raise Unsupported("bad typecast")
                return self.cast(s.type, e[2])
            if s.kind == "member":
                return self.method_call(("field", ("name", "Self"), fn[1]), e[2])
            symbol = s
        if symbol.kind in ("param", "local", "var") and symbol.type is not None \
                and symbol.type.kind == "proc" and not symbol.type.of_object and symbol.type.header is not None:
            pheader = symbol.type.header
            callee = self.global_var(symbol) if symbol.kind == "var" and symbol.name.lower() not in self.locals else self.cname(symbol)
            args = self.args(pheader, symbol.unit, e[2])
            params = self.c_params(pheader, symbol.unit, None)
            ret = self.result_ctype(pheader, symbol.unit)
            result = self.p.type_of(symbol.unit, pheader.result, self.p.scopes[symbol.unit]) if pheader.result is not None else Type("void", 0)
            return f"(({ret} (*)({params})){callee})({', '.join(args)})", result
        if symbol.kind != "routine":
            raise Unsupported(f"call of {symbol.kind}")
        routine = symbol.value
        header = routine.header if isinstance(routine, Routine) else routine
        if not isinstance(header, Header):
            raise Unsupported(f"call of {symbol.name}")
        enclosing = symbol.name.lower() in self.nested
        cname = self.cname(symbol)
        self.declare_routine(symbol, cname, header, enclosing=enclosing)
        if self.returns_string(header, symbol.unit):
            if statement:
                raise Unsupported("string function as a statement")
            args = self.args(header, symbol.unit, e[2])
            if enclosing:
                args.append("_BP")
            temp = self.string_temp()  # allocated after those of its arguments
            self.emit_before(f"{cname}({', '.join([temp] + args)});")
            return temp, STRING
        args = self.args(header, symbol.unit, e[2])
        if enclosing:
            args.append("_BP")
        result = self.p.type_of(symbol.unit, header.result, self.p.scopes[symbol.unit]) if header.result is not None else None
        return f"{cname}({', '.join(args)})", result or Type("void", 0)

    def cast(self, to: Type, values: list) -> tuple[str, Type]:
        if len(values) != 1:
            raise Unsupported("bad typecast")
        if values[0][0] == "name":
            sym = self.scope.get(values[0][1].lower())
            if sym is not None and sym.kind == "param" and sym.type is not None and sym.type.kind == "untyped":
                return f"(*({self.ctype(to, '(*)')}){self.cname(sym)})", to
        text, t = self.expr(values[0], to)
        if to.kind in ("int", "bool", "char", "enum") and t.kind in ("int", "bool", "char", "enum"):
            if to.size == 1 and t.size == 2 and values[0][0] == "bin" and "_AX" not in text:  # Delphi computes in AX
                return f"({scalar(to)})(_AX = {text})", to
            return (f"({scalar(to)})({text})" if t.size != to.size or t.signed != to.signed else text), to
        if to.kind in ("class", "external", "pointer") and t.kind in ("class", "external", "pointer"):
            if to.kind == "pointer" and to is not t:
                return f"(({self.ctype(to)}){text})", to
            return text, to
        if to.kind in ("pointer", "class", "external") and t.kind in ("int", "bool", "char", "enum"):
            return f"({self.ctype(to)})({text})", to
        if to.kind in ("int", "bool", "char", "enum") and t.kind in ("pointer", "class", "external"):
            return f"({scalar(to)})({text})", to
        if to.kind == "set" and to.size in (1, 2) and t.kind in ("int", "bool", "char", "enum", "set"):
            return f"({self.ctype(to)})({text})", to
        if to.kind in ("int", "bool", "char", "enum") and t.kind == "set" and t.size in (1, 2):
            return f"({scalar(to)})({text})", to
        if to.size > 0 and to.size == t.size and to.kind in ("record", "int", "bool", "char", "enum", "pointer", "class", "external", "set", "real") \
                and t.kind in ("record", "int", "bool", "char", "enum", "pointer", "class", "external", "set", "real"):
            return f"(*({self.ctype(to, '*')})({self.address(text)}))", to
        raise Unsupported("typecast")

    def args(self, header: Header, unit: str, values: list) -> list[str]:
        params = [(p, n) for p in header.params for n in p.names]
        if len(values) > len(params):
            raise Unsupported("default or missing arguments")
        if len(values) < len(params):
            missing = params[len(values):]
            if any(p.default is None for p, _ in missing):
                raise Unsupported("default or missing arguments")
            values = [*values, *(p.default for p, _ in missing)]
        out = []
        for (prm, _), v in zip(params, values):
            t = self.p.type_of(unit, prm.type, self.p.scopes[unit]) if prm.type is not None else None
            if t is None:
                out.append(_buffer_arg(self, v))
                continue
            if t.kind == "string":
                out.append(self.string(v))
                continue
            if t.kind == "proc" and not t.of_object and v[0] == "name":
                sym = self.lookup(v[1])
                if sym.kind == "routine":
                    routine = sym.value
                    rheader = routine.header if isinstance(routine, Routine) else routine
                    assert isinstance(rheader, Header)
                    cname = self.cname(sym)
                    self.declare_routine(sym, cname, rheader)
                    out.append(f"(void *){cname}")
                    continue
            by_ref = prm.mode in ("var", "out") or prm.mode == "const" and t.size > 4 or t.kind in ("record", "array") and t.size > 4
            text, vt = self.expr(v, t)
            if not by_ref and t.kind == "int" and t.size == 4 and vt.kind == "int" and vt.size == 1 and not vt.signed:
                text = f"(uint16_t){self.paren(text)}"  # Delphi zero-extends; C would promote to a signed int
            if t.kind == "file":
                out.append(text)
                continue
            if by_ref:
                text = self.address(text)
            out.append(text)
        return out

    def method_call(self, fn: tuple, values: list) -> tuple[str, Type]:
        if fn[1] == ("name", "Self"):
            if self.method_class is None:
                raise Unsupported("Self outside method")
            text, t = "Self", self.method_class
        else:
            text, t = self.expr(fn[1], None)
        if t.kind == "class" and t.is_object and text != "Self":
            text = self.address(text)
        return self.method_call_on(text, t, fn[2], values)

    def vcl_method(self, text: str, t: Type, key: str, values: list) -> tuple[str, Type] | None:
        if t.kind not in ("class", "external") or t.is_object:
            return None
        if key == "free" and not values:
            self.out.externs["TObject__Free"] = "extern void TObject__Free(void *Self);"
            return f"TObject__Free({text})", Type("void", 0)
        chain = self.vcl_chain(t)
        if not values and (vcl := self.vcl_member(text, t, key)) is not None:
            return vcl
        if key == "assign" and len(values) == 1 and (chain & {"tbitmap", "tpicture", "tpersistent", "tstrings", "tstringlist"}):
            src, _ = self.expr(values[0], POINTER)
            return f"(*(void (**)(void *, void *))(*(uint8_t **){self.paren(text)} + 8))({src}, {text})", Type("void", 0)
        if "tcanvas" in chain and key == "draw" and len(values) == 3:
            x, _ = self.expr(values[0], INTEGER)
            y, _ = self.expr(values[1], INTEGER)
            g, _ = self.expr(values[2], POINTER)
            self.out.externs["TCanvas__Draw"] = "extern void TCanvas__Draw(int X, int Y, TObject Graphic, void *Self);"
            return f"TCanvas__Draw({x}, {y}, {g}, {text})", Type("void", 0)
        if "tpicture" in chain and key == "loadfromfile" and len(values) == 1:
            fn_arg = self.string(values[0])
            self.out.externs["TPicture__LoadFromFile"] = "extern void TPicture__LoadFromFile(uint8_t *FileName, void *Self);"
            return f"TPicture__LoadFromFile({fn_arg}, {text})", Type("void", 0)
        if "tbitmap" in chain and key == "loadfromfile" and len(values) == 1:
            fn_arg = self.string(values[0])
            return f"(*(void (**)(uint8_t *, void *))(*(uint8_t **){self.paren(text)} + 0x30))({fn_arg}, {text})", Type("void", 0)
        if chain & {"tstrings", "tstringlist"}:
            if key == "add" and len(values) == 1:
                s = self.string(values[0])
                self.out.externs["TStrings__Add"] = "extern int TStrings__Add(uint8_t *S, void *Self);"
                return f"TStrings__Add({s}, {text})", INTEGER
            if key == "addobject" and len(values) == 2:
                s = self.string(values[0])
                obj, _ = self.expr(values[1], POINTER)
                self.out.externs["TStrings__AddObject"] = "extern int TStrings__AddObject(uint8_t *S, void *Obj, void *Self);"
                return f"TStrings__AddObject({s}, {obj}, {text})", INTEGER
            if key == "indexof" and len(values) == 1:
                s = self.string(values[0])
                self.out.externs["TStrings__IndexOf"] = "extern int TStrings__IndexOf(uint8_t *S, void *Self);"
                return f"TStrings__IndexOf({s}, {text})", INTEGER
            if key == "delete" and len(values) == 1:
                idx, _ = self.expr(values[0], INTEGER)
                self.out.externs["TStrings__Delete"] = "extern void TStrings__Delete(int Index, void *Self);"
                return f"TStrings__Delete({idx}, {text})", Type("void", 0)
        if "tlist" in chain:
            if key == "add" and len(values) == 1:
                item, _ = self.expr(values[0], POINTER)
                self.out.externs["TList__Add"] = "extern int TList__Add(void *Item, void *Self);"
                return f"TList__Add({item}, {text})", INTEGER
            if key == "remove" and len(values) == 1:
                item, _ = self.expr(values[0], POINTER)
                self.out.externs["TList__Remove"] = "extern int TList__Remove(void *Item, void *Self);"
                return f"TList__Remove({item}, {text})", INTEGER
            if key == "indexof" and len(values) == 1:
                item, _ = self.expr(values[0], POINTER)
                self.out.externs["TList__IndexOf"] = "extern int TList__IndexOf(void *Item, void *Self);"
                return f"TList__IndexOf({item}, {text})", INTEGER
            if key == "delete" and len(values) == 1:
                idx, _ = self.expr(values[0], INTEGER)
                self.out.externs["TList__Delete"] = "extern void TList__Delete(int Index, void *Self);"
                return f"TList__Delete({idx}, {text})", Type("void", 0)
        if chain & {"tcontrol", "tform", "twincontrol", "timage", "tpanel", "tedit", "tbutton", "tlabel", "tspeedbutton"}:
            if key == "setbounds" and len(values) == 4:
                a = [self.expr(v, INTEGER)[0] for v in values]
                return f"(*(void (**)(int, int, int, int, void *))(*(uint8_t **){self.paren(text)} + 0x4C))({', '.join([*a, text])})", Type("void", 0)
        return None

    def method_call_on(self, text: str, t: Type, name: str, values: list) -> tuple[str, Type]:
        key = name.lower()
        if (vcl := self.vcl_method(text, t, key, values)) is not None:
            return vcl
        if t.kind != "class":
            raise Unsupported(f"method of {t.kind}")
        if key not in t.methods:
            raise Unsupported(f"method {name}")
        header, owner = t.methods[key]
        if "virtual" in header.directives or "dynamic" in header.directives or "override" in header.directives:
            if t.is_object and key in t.vmt_slots and t.vmt_offset is not None:
                return self.emit_object_virtual_call(text, t, header, owner, t.vmt_slots[key], values)
            raise Unsupported("virtual method")
        extra: list[str] = []
        if t.is_object and header.kind == "constructor":
            vmt = f"{t.name}_VMT"
            self.out.externs[vmt] = f"extern uint8_t NEAR {vmt}[];"
            extra = [f"(_AX = (uint16_t)({vmt}), _AX)"]
        elif t.is_object and header.kind == "destructor":
            extra = ["(_AX = 0, _AX)"]
        return self.emit_method_call(text, t, header, owner, values, extra)

    def emit_object_virtual_call(self, text: str, t: Type, header: Header, owner: str, slot: int, values: list) -> tuple[str, Type]:
        """Emit an indirect near-VMT call matching `VMT_METHOD(Type, *Self, Slot)` in Delphi 1."""
        sname = self.struct(t)
        owner_unit = next((u for u, sc in self.p.scopes.items() if owner.lower() in sc and sc[owner.lower()].kind == "type"), self.unit)
        params = self.c_params(header, owner_unit, t)
        ret = self.result_ctype(header, owner_unit)
        fn_type = f"TVmtFn_{zlib.crc32(f'{ret}({params})'.encode()) & 0xFFFFFF:06x}"
        if fn_type not in self.out.externs:
            self.out.externs[fn_type] = f"typedef {ret} (*{fn_type})({params});"
        vmt = f"((struct {sname} *){self.paren(text)})->Vmt"
        args = self.args(header, owner_unit, values)
        if self.returns_string(header, owner_unit):
            temp = self.string_temp()
            self.emit_before(f"(*({fn_type} NEAR *)({vmt} + {hex(slot)}))({', '.join([temp, *args, text])});")
            return temp, STRING
        result = self.p.type_of(owner_unit, header.result, self.p.scopes[owner_unit]) if header.result is not None else Type("void", 0)
        return f"(*({fn_type} NEAR *)({vmt} + {hex(slot)}))({', '.join([*args, text])})", result

    def inherited_call(self, name: str | None, values: list) -> tuple[str, Type]:
        if self.method_class is None or self.method_class.parent is None or self.method_class.parent.kind != "class":
            raise Unsupported("expression inherited")
        parent = self.method_class.parent
        mname = name or self.routine.header.name.rpartition(".")[2]
        key = mname.lower()
        if key not in parent.methods:
            raise Unsupported("expression inherited")
        header, owner = parent.methods[key]
        if name is None and not values:
            values = [("name", n) for p in self.routine.header.params for n in p.names]
        extra = ["(_AX = 0, _AX)"] if parent.is_object and header.kind in ("constructor", "destructor") else []
        return self.emit_method_call("Self", parent, header, owner, values, extra)

    def emit_method_call(self, text: str, t: Type, header: Header, owner: str, values: list, extra: list[str] | None = None) -> tuple[str, Type]:
        cname = f"{owner}__{header.name}"
        owner_unit = next((u for u, sc in self.p.scopes.items() if owner.lower() in sc and sc[owner.lower()].kind == "type"), self.unit)
        is_str = self.returns_string(header, owner_unit)
        if cname not in self.out.externs:
            params = self.c_params(header, owner_unit, t)
            tag = "/* STRING RESULT */ " if is_str else ""
            self.out.externs[cname] = f"{tag}extern {self.result_ctype(header, owner_unit)} {cname}({params});"
        args = self.args(header, owner_unit, values)
        tail = [*(extra or []), text]
        if is_str:
            temp = self.string_temp()
            self.emit_before(f"{cname}({', '.join([temp, *args, *tail])});")
            return temp, STRING
        result = self.p.type_of(owner_unit, header.result, self.p.scopes[owner_unit]) if header.result is not None else Type("void", 0)
        return f"{cname}({', '.join([*args, *tail])})", result


def intrinsic_inc(tr: Translator, args: list, op: str = "+") -> tuple[str, Type]:
    if len(args) not in (1, 2):
        raise Unsupported("Inc/Dec arguments")
    target, t = tr.lvalue(args[0])
    if len(args) == 1:
        return f"{target}{op}{op}", Type("void", 0)
    amount, _ = tr.expr(args[1], t)
    return f"{target} {op}= {amount}", Type("void", 0)


def intrinsic_abs(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 1:
        raise Unsupported("Abs arguments")
    text, t = tr.expr(args[0], INTEGER)
    if t.kind == "real":
        tr.out.externs["fabs"] = "extern double CDECL fabs(double);"
        return f"fabs({text})", t
    if t.kind != "int":
        raise Unsupported(f"Abs of {t.kind}")
    if t.size == 4:
        tr.out.externs["LONG_ABS"] = "extern int32_t LONG_ABS(int32_t Value);"
        return f"LONG_ABS({text})", LONGINT
    tr.out.externs["__abs__"] = "int CDECL __abs__(int);"
    return f"__abs__({text})", INTEGER


def intrinsic_round(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 1:
        raise Unsupported("Round arguments")
    text, _ = tr.expr(args[0], BUILTINS["double"])
    return f"((int32_t){tr.paren(text)})", LONGINT


def intrinsic_sqr(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 1:
        raise Unsupported("Sqr arguments")
    text, t = tr.expr(args[0], None)
    p = tr.paren(text)
    return f"({p} * {p})", t


def intrinsic_math(name: str, cname: str):
    def translate(tr: Translator, args: list) -> tuple[str, Type]:
        if len(args) != 1:
            raise Unsupported(f"{name} arguments")
        tr.out.externs[cname] = f"extern double {cname}(double Value);"
        text, _ = tr.expr(args[0], BUILTINS["double"])
        return f"{cname}({text})", BUILTINS["double"]
    return translate


def intrinsic_freeandnil(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 1:
        raise Unsupported("FreeAndNil arguments")
    text, t = tr.lvalue(args[0])
    if t.kind not in ("class", "external", "pointer"):
        raise Unsupported(f"FreeAndNil on {t.kind}")
    tr.out.externs["TObject__Free"] = "extern void TObject__Free(void *Self);"
    return f"(TObject__Free({text}), {text} = 0)", Type("void", 0)


def intrinsic_read(tr: Translator, args: list, ln: bool) -> tuple[str, Type]:
    if not args:
        raise Unsupported("Read without file")
    file, ft = tr.expr(args[0], None)
    if ft.kind != "file":
        raise Unsupported("Read without file")
    end_fn = "ReadLnEnd" if ln else "ReadEnd"
    tr.out.externs[end_fn] = f"extern void {end_fn}(void *F);"
    ops: list[str] = []
    for arg in args[1:]:
        target, tt = tr.lvalue(arg)
        if tt.kind == "string":
            tr.out.externs["ReadString"] = "/* STRING RESULT */ extern void ReadString(void *F, uint8_t *S, uint16_t MaxLength);"
            ops.append(f"ReadString({file}, {target}, {tt.hi})")
        elif tt.kind == "int":
            tr.out.externs["ReadInteger"] = "/* FILE STAYS */ extern int32_t ReadInteger(void *F);"
            ops.append(f"{target} = ReadInteger({file})")
        elif tt.kind == "char":
            tr.out.externs["ReadChar"] = "/* FILE STAYS */ extern uint8_t ReadChar(void *F);"
            ops.append(f"{target} = ReadChar({file})")
        else:
            raise Unsupported(f"Read of {tt.kind}")
    if not ops:
        return f"{end_fn}({file})", Type("void", 0)
    return f"{end_fn}(({', '.join(ops)}, {file}))", Type("void", 0)


def intrinsic_ord(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 1:
        raise Unsupported("Ord arguments")
    text, t = tr.expr(args[0], None)
    return text, t


def intrinsic_chr(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 1:
        raise Unsupported("Chr arguments")
    text, t = tr.expr(args[0], BYTE)
    return (text if t.size == 1 and not t.signed else f"(uint8_t){tr.paren(text)}"), CHAR


def intrinsic_succ(tr: Translator, args: list, delta: int = 1) -> tuple[str, Type]:
    if len(args) != 1:
        raise Unsupported("Succ/Pred arguments")
    text, t = tr.expr(args[0], None)
    return f"({tr.paren(text)} {'+' if delta > 0 else '-'} 1)", t


def intrinsic_odd(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 1:
        raise Unsupported("Odd arguments")
    text, _ = tr.expr(args[0], INTEGER)
    return f"({tr.paren(text)} & 1)", BOOLEAN


def intrinsic_lo(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 1:
        raise Unsupported("Lo arguments")
    text, _ = tr.expr(args[0], WORD)
    return f"(uint8_t){tr.paren(text)}", BYTE


def intrinsic_hi(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 1:
        raise Unsupported("Hi arguments")
    text, _ = tr.expr(args[0], WORD)
    return f"(uint8_t)((uint16_t){tr.paren(text)} >> 8)", BYTE


def intrinsic_swap(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 1:
        raise Unsupported("Swap arguments")
    text, _ = tr.expr(args[0], WORD)
    p = tr.paren(text)
    return f"(uint16_t)(((uint16_t){p} >> 8) | ((uint16_t){p} << 8))", WORD


def intrinsic_bound(tr: Translator, args: list, which: int) -> tuple[str, Type]:
    if len(args) != 1:
        raise Unsupported("Low/High arguments")
    v = tr.p.fold(tr.unit, ("call", ("name", "Low" if which == 0 else "High"), args), tr.scope)
    if not isinstance(v, int):
        saved = copy.deepcopy((tr.out.structs, tr.out.externs))
        try:
            text, t = tr.expr(args[0], None)
        finally:
            tr.out.structs, tr.out.externs = saved
        if t.kind == "array" and t.size == 0:
            if which == 0:
                return "0", INTEGER
            if args[0][0] == "name":
                return f"{text}_High", INTEGER
        b = type_bounds(t)
        if b is None:
            raise Unsupported("Low/High of unbounded type")
        v = b[which]
    return (str(v) if -10 < v < 10 else hex(v) if v >= 0 else str(v)), (INTEGER if -32768 <= v <= 32767 else WORD if v <= 65535 else LONGINT)


def pointer_slot(tr: Translator, e: object) -> str:
    text, t = tr.expr(e, None)
    if t.kind not in ("pointer", "class", "external"):
        raise Unsupported(f"heap call on {t.kind}")
    return text


def intrinsic_new(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) not in (1, 2):
        raise Unsupported("New arguments")
    first = args[0]
    if len(args) == 2:
        ptr_t: Type | None = None
        target_lval: str | None = None
        if first[0] == "name":
            sym = tr.scope.get(first[1].lower()) or tr.p.find_public(tr.unit, first[1].lower())
            if sym is not None and sym.kind == "type" and sym.type is not None:
                ptr_t = sym.type
        if ptr_t is None:
            target_lval, ptr_t = tr.lvalue(first)
        if ptr_t.kind != "pointer" or ptr_t.target is None or ptr_t.target.kind != "class" or not ptr_t.target.is_object:
            raise Unsupported("New on non-object")
        obj_t = ptr_t.target
        ctor_node = args[1]
        if ctor_node[0] == "name":
            mname, margs = ctor_node[1], []
        elif ctor_node[0] == "call" and ctor_node[1][0] == "name":
            mname, margs = ctor_node[1][1], ctor_node[2]
        else:
            raise Unsupported("New constructor")
        if mname.lower() not in obj_t.methods:
            raise Unsupported(f"object member {mname}")
        header, owner = obj_t.methods[mname.lower()]
        vmt = f"{obj_t.name}_VMT"
        tr.out.externs[vmt] = f"extern uint8_t NEAR {vmt}[];"
        call_text, _ = tr.emit_method_call("0", obj_t, header, owner, margs, [f"(_AX = (uint16_t)({vmt}), _AX)"])
        if target_lval is not None:
            return f"{target_lval} = {call_text}", Type("void", 0)
        return call_text, ptr_t
    slot, pt = tr.lvalue(first)
    if pt.kind != "pointer" or pt.target is None or pt.target.size <= 0:
        raise Unsupported("New target")
    tr.out.externs["GetMem"] = "extern void *GetMem(uint16_t Size);"
    return f"{slot} = GetMem({hex(pt.target.size)})", Type("void", 0)


def intrinsic_dispose(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) not in (1, 2):
        raise Unsupported("Dispose arguments")
    slot, pt = tr.lvalue(args[0])
    if pt.kind != "pointer" or pt.target is None:
        raise Unsupported("Dispose target")
    if len(args) == 2 and pt.target.kind == "class" and pt.target.is_object:
        obj_t = pt.target
        dtor_node = args[1]
        if dtor_node[0] == "name":
            mname, margs = dtor_node[1], []
        elif dtor_node[0] == "call" and dtor_node[1][0] == "name":
            mname, margs = dtor_node[1][1], dtor_node[2]
        else:
            raise Unsupported("Dispose destructor")
        if mname.lower() not in obj_t.methods:
            raise Unsupported(f"object member {mname}")
        header, owner = obj_t.methods[mname.lower()]
        return tr.emit_method_call(slot, obj_t, header, owner, margs, ["(_AX = 1, _AX)"])
    if pt.target.size <= 0:
        raise Unsupported("Dispose target")
    tr.out.externs["FreeMem"] = "extern void FreeMem(TObject *Slot, uint16_t Size);"
    return f"FreeMem(*(TObject *)&{slot}, {hex(pt.target.size)})", Type("void", 0)


def intrinsic_getmem(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 2:
        raise Unsupported("GetMem arguments")
    tr.out.externs["GetMem"] = "extern void *GetMem(uint16_t Size);"
    slot = pointer_slot(tr, args[0])
    size, _ = tr.expr(args[1], WORD)
    return f"*(void **)&{slot} = GetMem({size})", Type("void", 0)


def intrinsic_freemem(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 2:
        raise Unsupported("FreeMem without size")
    tr.out.externs["FreeMem"] = "extern void FreeMem(TObject P, uint16_t Size);"
    slot = pointer_slot(tr, args[0])
    size, _ = tr.expr(args[1], WORD)
    return f"FreeMem(*(TObject *)&{slot}, {size})", Type("void", 0)


def intrinsic_random(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 1:
        raise Unsupported("Random without a range")
    tr.out.externs["Random"] = "extern uint16_t Random(uint16_t Range);"
    return f"Random({tr.expr(args[0], WORD)[0]})", WORD


def intrinsic_randomize(tr: Translator, args: list) -> tuple[str, Type]:
    tr.out.externs["Randomize"] = "extern void Randomize(void);"
    return "Randomize()", Type("void", 0)


def intrinsic_sizeof(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 1:
        raise Unsupported("SizeOf arguments")
    size = tr.p.fold(tr.unit, ("call", ("name", "SizeOf"), args), tr.scope)
    if not isinstance(size, int) or size <= 0:
        saved = copy.deepcopy((tr.out.structs, tr.out.externs))
        try:
            _, t = tr.expr(args[0], None)
        finally:
            tr.out.structs, tr.out.externs = saved
        if t.size <= 0:
            raise Unsupported("SizeOf an expression")
        size = t.size
    return hex(size), WORD


def intrinsic_length(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 1:
        raise Unsupported("Length arguments")
    return f"{tr.string(args[0])}[0]", Type("int", 1)


def _buffer_arg(tr: Translator, arg: object) -> str:
    if isinstance(arg, tuple) and arg[0] == "deref":
        ptr, pt = tr.expr(arg[1], None)
        if pt.kind == "pointer":
            return ptr
    if isinstance(arg, tuple) and arg[0] == "name":
        sym = tr.scope.get(arg[1].lower())
        if sym is not None and sym.kind == "param" and sym.type is not None and sym.type.kind == "untyped":
            return tr.cname(sym)
    text, bt = tr.expr(arg, None)
    if bt.kind not in ("string", "array", "file") and not (isinstance(arg, tuple) and arg[0] == "deref" and bt.kind == "pointer"):
        return tr.address(text)
    return text


def intrinsic_fillchar(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 3:
        raise Unsupported("FillChar arguments")
    tr.out.externs["FillChar"] = "/* REF ARGS */ extern void FillChar(void *Dest, uint16_t Count, uint8_t Value);"
    dest = _buffer_arg(tr, args[0])
    count, _ = tr.expr(args[1], WORD)
    val, _ = tr.expr(args[2], BYTE)
    return f"FillChar({dest}, {count}, {val})", Type("void", 0)


def intrinsic_move(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 3:
        raise Unsupported("Move arguments")
    tr.out.externs["Move"] = "/* REF ARGS */ extern void Move(void *Source, void *Dest, uint16_t Count);"
    src = _buffer_arg(tr, args[0])
    dst = _buffer_arg(tr, args[1])
    count, _ = tr.expr(args[2], WORD)
    return f"Move({src}, {dst}, {count})", Type("void", 0)


def _is_text_file(ft: Type) -> bool:
    return ft.name.lower() == "text" or ft.size == 256


def intrinsic_assign(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 2:
        raise Unsupported("Assign arguments")
    file, ft = tr.expr(args[0], None)
    if ft.kind != "file":
        raise Unsupported("Assign arguments")
    fname = tr.string(args[1])
    fn = "AssignText" if _is_text_file(ft) else "AssignFile"
    tr.out.externs[fn] = f"extern void {fn}(void *F, uint8_t *FileName);"
    return f"{fn}({file}, {fname})", Type("void", 0)


def intrinsic_reset_rewrite(tr: Translator, args: list, verb: str) -> tuple[str, Type]:
    if len(args) not in (1, 2):
        raise Unsupported(f"{verb} arguments")
    file, ft = tr.expr(args[0], None)
    if ft.kind != "file":
        raise Unsupported(f"{verb} arguments")
    if _is_text_file(ft):
        fn = f"{verb}Text"
        tr.out.externs[fn] = f"extern void {fn}(void *F);"
        return f"{fn}({file})", Type("void", 0)
    fn = f"{verb}File"
    tr.out.externs[fn] = f"extern void {fn}(void *F, uint16_t RecordSize);"
    rec = tr.expr(args[1], WORD)[0] if len(args) == 2 else "128"
    return f"{fn}({file}, {rec})", Type("void", 0)


def intrinsic_close(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 1:
        raise Unsupported("Close arguments")
    file, ft = tr.expr(args[0], None)
    if ft.kind != "file":
        raise Unsupported("Close arguments")
    fn = "CloseText" if _is_text_file(ft) else "CloseFile"
    tr.out.externs[fn] = f"extern void {fn}(void *F);"
    return f"{fn}({file})", Type("void", 0)


def intrinsic_eof(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 1:
        raise Unsupported("Eof arguments")
    file, ft = tr.expr(args[0], None)
    if ft.kind != "file":
        raise Unsupported("Eof arguments")
    tr.out.externs["Eof"] = "extern uint8_t Eof(void *F);"
    return f"Eof({file})", BOOLEAN


def intrinsic_filesize(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 1:
        raise Unsupported("FileSize arguments")
    file, ft = tr.expr(args[0], None)
    if ft.kind != "file":
        raise Unsupported("FileSize arguments")
    tr.out.externs["FileSize"] = "extern int32_t FileSize(void *F);"
    return f"FileSize({file})", LONGINT


def intrinsic_seek(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 2:
        raise Unsupported("Seek arguments")
    file, ft = tr.expr(args[0], None)
    if ft.kind != "file":
        raise Unsupported("Seek arguments")
    pos, _ = tr.expr(args[1], LONGINT)
    tr.out.externs["SeekFile"] = "extern void SeekFile(void *F, int32_t Position);"
    return f"SeekFile({file}, {pos})", Type("void", 0)


def intrinsic_ioresult(tr: Translator, args: list) -> tuple[str, Type]:
    tr.out.externs["IOResult"] = "extern int IOResult(void);"
    return "IOResult()", INTEGER


def intrinsic_halt(tr: Translator, args: list) -> tuple[str, Type]:
    tr.out.externs["SysHalt"] = "extern void SysHalt(void);"
    code = tr.expr(args[0], INTEGER)[0] if args else "0"
    return f"(_AX = {tr.paren(code)}, SysHalt())", Type("void", 0)


def intrinsic_copy(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 3:
        raise Unsupported("Copy arguments")
    tr.out.externs["SysCopy"] = "/* STRING RESULT */ extern void SysCopy(uint8_t *Temp, uint8_t *S, int Index, int Count);"
    s = tr.string(args[0])
    idx, _ = tr.expr(args[1], INTEGER)
    cnt, _ = tr.expr(args[2], INTEGER)
    temp = tr.string_temp()
    tr.emit_before(f"SysCopy({temp}, {s}, {idx}, {cnt});")
    return temp, STRING


def intrinsic_delete(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 3:
        raise Unsupported("Delete arguments")
    tr.out.externs["SysDelete"] = "extern void SysDelete(uint8_t *S, int Index, int Count);"
    s, st = tr.lvalue(args[0])
    if st.kind != "string":
        raise Unsupported("Delete arguments")
    idx, _ = tr.expr(args[1], INTEGER)
    cnt, _ = tr.expr(args[2], INTEGER)
    return f"SysDelete({s}, {idx}, {cnt})", Type("void", 0)


def intrinsic_insert(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 3:
        raise Unsupported("Insert arguments")
    tr.out.externs["SysInsert"] = "extern void SysInsert(uint8_t *Source, uint8_t *S, uint16_t MaxLength, int Index);"
    src = tr.string(args[0])
    dst, dt = tr.lvalue(args[1])
    if dt.kind != "string":
        raise Unsupported("Insert arguments")
    idx, _ = tr.expr(args[2], INTEGER)
    return f"SysInsert({src}, {dst}, {dt.hi}, {idx})", Type("void", 0)


def intrinsic_inttostr(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 1:
        raise Unsupported("IntToStr arguments")
    text, t = tr.expr(args[0], LONGINT)
    temp = tr.string_temp()
    tr.emit_before(f"{tr.rtl('IntToStr')}({temp}, {text if t.size == 4 else f'(int32_t){tr.paren(text)}'});")
    return temp, STRING


def intrinsic_strtoint(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 1:
        raise Unsupported("StrToInt arguments")
    tr.out.externs["StrToInt"] = "extern int32_t StrToInt(uint8_t *S);"
    return f"StrToInt({tr.string(args[0])})", LONGINT


def intrinsic_file_bool(name: str):
    def translate(tr: Translator, args: list) -> tuple[str, Type]:
        if len(args) != 1:
            raise Unsupported(f"{name} arguments")
        tr.out.externs[name] = f"extern uint8_t {name}(uint8_t *FileName);"
        return f"{name}({tr.string(args[0])})", BOOLEAN
    return translate


def intrinsic_assigned(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 1:
        raise Unsupported("Assigned arguments")
    text, t = tr.expr(args[0], None)
    if t.kind not in ("pointer", "class", "external", "proc"):
        raise Unsupported(f"Assigned of {t.kind}")
    return f"({tr.paren(text)} != 0)", BOOLEAN


def intrinsic_ptr(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 2:
        raise Unsupported("Ptr arguments")
    seg, _ = tr.expr(args[0], WORD)
    ofs, _ = tr.expr(args[1], WORD)
    return f"(void *)(((uint32_t)(uint16_t){tr.paren(seg)} << 16) | (uint16_t){tr.paren(ofs)})", POINTER


def intrinsic_addr(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 1:
        raise Unsupported("Addr arguments")
    return tr.expr(("addr", args[0]), None)


def intrinsic_set_mutate(tr: Translator, args: list, add: bool) -> tuple[str, Type]:
    if len(args) != 2:
        raise Unsupported("Include/Exclude arguments")
    target, tt = tr.lvalue(args[0])
    if tt.kind != "set" or tt.size not in (1, 2) or tt.lo != 0:
        raise Unsupported("Include/Exclude on large set")
    elem, _ = tr.expr(args[1], BYTE)
    cast = "uint8_t" if tt.size == 1 else "uint16_t"
    op = "|= " if add else "&= ~"
    return f"({target} {op}({cast})(1 << {tr.paren(elem)}))", Type("void", 0)


def intrinsic_upcase(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 1:
        raise Unsupported("UpCase arguments")
    tr.out.externs["UpCase"] = "extern uint8_t UpCase(uint8_t Ch);"
    return f"UpCase({tr.expr(args[0], CHAR)[0]})", CHAR


def intrinsic_pos(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 2:
        raise Unsupported("Pos arguments")
    tr.out.externs["SysPos"] = "/* REF ARGS */ extern uint8_t SysPos(uint8_t *Substr, uint8_t *S);"
    return f"SysPos({tr.string(args[0])}, {tr.string(args[1])})", BYTE


def intrinsic_strpcopy(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 2:
        raise Unsupported("StrPCopy arguments")
    tr.out.externs["StrPCopy"] = "extern char *StrPCopy(char *Dest, uint8_t *Source);"
    dest, _ = tr.expr(args[0], None)
    return f"StrPCopy({dest}, {tr.string(args[1])})", BUILTINS["pchar"]


def intrinsic_date(tr: Translator, args: list) -> tuple[str, Type]:
    tr.out.externs["Date"] = "extern double Date(void);"
    return "Date()", BUILTINS["double"]


def intrinsic_datetostr(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 1:
        raise Unsupported("DateToStr arguments")
    tr.out.externs["DateToStr"] = "/* STRING RESULT */ extern void DateToStr(uint8_t *Temp, double Date);"
    temp = tr.string_temp()
    val, _ = tr.expr(args[0], BUILTINS["double"])
    tr.emit_before(f"DateToStr({temp}, {val});")
    return temp, STRING


def block_io(name: str):
    def translate(tr: Translator, args: list) -> tuple[str, Type]:
        if len(args) not in (3, 4):
            raise Unsupported(f"{name} arguments")
        tr.out.externs[name] = f"/* REF ARGS */ extern void {name}(void *F, void *Buf, uint16_t Count, uint16_t *Result);"
        file, ft = tr.expr(args[0], None)
        if ft.kind != "file":
            raise Unsupported(f"{name} arguments")
        buffer = _buffer_arg(tr, args[1])
        count, _ = tr.expr(args[2], WORD)
        result = f"&{tr.expr(args[3], None)[0]}" if len(args) > 3 else "0"
        return f"{name}({file}, {buffer}, {count}, {result})", Type("void", 0)
    return translate


def intrinsic_str_fn(name: str):
    def translate(tr: Translator, args: list) -> tuple[str, Type]:
        if len(args) != 1:
            raise Unsupported(f"{name} arguments")
        tr.out.externs[name] = f"/* STRING RESULT */ extern void {name}(uint8_t *Result, uint8_t *S);"
        s = tr.string(args[0])
        temp = tr.string_temp()
        tr.emit_before(f"{name}({temp}, {s});")
        return temp, STRING
    return translate


def intrinsic_setlength(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 2:
        raise Unsupported("SetLength arguments")
    target, t = tr.lvalue(args[0])
    n, _ = tr.expr(args[1], INTEGER)
    if t.kind == "string":
        return f"{target}[0] = (uint8_t){tr.paren(n)}", Type("void", 0)
    if t.kind == "array":
        tr.out.externs["DynArraySetLength"] = "extern void DynArraySetLength(void *Array, int Length);"
        return f"DynArraySetLength({tr.address(target)}, {n})", Type("void", 0)
    raise Unsupported(f"SetLength of {t.kind}")


def intrinsic_win_api(name: str, decl: str, ret: Type, arg_specs: tuple[tuple[str, Type], ...]):
    """Lower a Win16/Win32 API call (`win16.h`) with exact argument modes (`val`, `ref`, `str`)."""
    def translate(tr: Translator, args: list) -> tuple[str, Type]:
        if len(args) != len(arg_specs):
            raise Unsupported(f"{name} arguments")
        tr.out.externs[name] = decl
        parts: list[str] = []
        for arg, (mode, typ) in zip(args, arg_specs):
            if mode == "str":
                parts.append(tr.string(arg))
            elif mode == "ref":
                text, _ = tr.expr(arg, typ)
                parts.append(tr.address(text))
            else:
                text, _ = tr.expr(arg, typ)
                parts.append(text)
        return f"{name}({', '.join(parts)})", ret
    return translate


ZERO_ARG_INTRINSICS = frozenset({"ioresult", "randomize", "halt", "date", "gettickcount"})

INTRINSICS = {
    "length": intrinsic_length,
    "blockread": block_io("BlockRead"),
    "blockwrite": block_io("BlockWrite"),
    "getmem": intrinsic_getmem,
    "freemem": intrinsic_freemem,
    "new": intrinsic_new,
    "dispose": intrinsic_dispose,
    "random": intrinsic_random,
    "randomize": intrinsic_randomize,
    "sizeof": intrinsic_sizeof,
    "low": lambda tr, a: intrinsic_bound(tr, a, 0),
    "high": lambda tr, a: intrinsic_bound(tr, a, 1),
    "inc": intrinsic_inc,
    "dec": lambda tr, a: intrinsic_inc(tr, a, "-"),
    "ord": intrinsic_ord,
    "chr": intrinsic_chr,
    "succ": lambda tr, a: intrinsic_succ(tr, a, 1),
    "pred": lambda tr, a: intrinsic_succ(tr, a, -1),
    "odd": intrinsic_odd,
    "lo": intrinsic_lo,
    "hi": intrinsic_hi,
    "swap": intrinsic_swap,
    "abs": intrinsic_abs,
    "round": intrinsic_round,
    "trunc": intrinsic_round,
    "sqr": intrinsic_sqr,
    "sin": intrinsic_math("Sin", "SysSin"),
    "cos": intrinsic_math("Cos", "cos"),
    "sqrt": intrinsic_math("Sqrt", "sqrt"),
    "freeandnil": intrinsic_freeandnil,
    "read": lambda tr, a: intrinsic_read(tr, a, False),
    "readln": lambda tr, a: intrinsic_read(tr, a, True),
    "fillchar": intrinsic_fillchar,
    "move": intrinsic_move,
    "assign": intrinsic_assign,
    "assignfile": intrinsic_assign,
    "reset": lambda tr, a: intrinsic_reset_rewrite(tr, a, "Reset"),
    "rewrite": lambda tr, a: intrinsic_reset_rewrite(tr, a, "Rewrite"),
    "close": intrinsic_close,
    "closefile": intrinsic_close,
    "eof": intrinsic_eof,
    "filesize": intrinsic_filesize,
    "seek": intrinsic_seek,
    "ioresult": intrinsic_ioresult,
    "halt": intrinsic_halt,
    "copy": intrinsic_copy,
    "delete": intrinsic_delete,
    "insert": intrinsic_insert,
    "inttostr": intrinsic_inttostr,
    "strtoint": intrinsic_strtoint,
    "fileexists": intrinsic_file_bool("FileExists"),
    "deletefile": intrinsic_file_bool("DeleteFile"),
    "assigned": intrinsic_assigned,
    "ptr": intrinsic_ptr,
    "addr": intrinsic_addr,
    "include": lambda tr, a: intrinsic_set_mutate(tr, a, True),
    "exclude": lambda tr, a: intrinsic_set_mutate(tr, a, False),
    "upcase": intrinsic_upcase,
    "pos": intrinsic_pos,
    "strpcopy": intrinsic_strpcopy,
    "date": intrinsic_date,
    "datetostr": intrinsic_datetostr,
    # Win16/Win32 APIs (win16.h / vcl.h)
    "bitblt": intrinsic_win_api(
        "BitBlt",
        "extern int BitBlt(HDC DestDC, int X, int Y, int Width, int Height, HDC SrcDC, int XSrc, int YSrc, uint32_t Rop);",
        INTEGER,
        (("val", WORD), ("val", INTEGER), ("val", INTEGER), ("val", INTEGER), ("val", INTEGER),
         ("val", WORD), ("val", INTEGER), ("val", INTEGER), ("val", LONGINT)),
    ),
    "stretchblt": intrinsic_win_api(
        "StretchBlt",
        "extern int StretchBlt(HDC DestDC, int X, int Y, int Width, int Height, HDC SrcDC, int XSrc, int YSrc, int SrcWidth, int SrcHeight, int32_t Rop);",
        INTEGER,
        (("val", WORD), ("val", INTEGER), ("val", INTEGER), ("val", INTEGER), ("val", INTEGER),
         ("val", WORD), ("val", INTEGER), ("val", INTEGER), ("val", INTEGER), ("val", INTEGER), ("val", LONGINT)),
    ),
    "getpixel": intrinsic_win_api(
        "GetPixel",
        "extern uint32_t GetPixel(HDC DC, int X, int Y);",
        LONGINT,
        (("val", WORD), ("val", INTEGER), ("val", INTEGER)),
    ),
    "setstretchbltmode": intrinsic_win_api(
        "SetStretchBltMode",
        "extern int SetStretchBltMode(HDC DC, int Mode);",
        INTEGER,
        (("val", WORD), ("val", INTEGER)),
    ),
    "getcursorpos": intrinsic_win_api(
        "GetCursorPos",
        "extern void GetCursorPos(TPoint *Point);",
        Type("void", 0),
        (("ref", BUILTINS["tpoint"]),),
    ),
    "gettickcount": intrinsic_win_api(
        "GetTickCount",
        "extern int32_t GetTickCount(void);",
        LONGINT,
        (),
    ),
    "setrect": intrinsic_win_api(
        "SetRect",
        "extern void SetRect(TRect *Rect, int Left, int Top, int Right, int Bottom);",
        Type("void", 0),
        (("ref", BUILTINS["trect"]), ("val", INTEGER), ("val", INTEGER), ("val", INTEGER), ("val", INTEGER)),
    ),
    "messagebeep": intrinsic_win_api(
        "MessageBeep",
        "extern void MessageBeep(uint16_t Type);",
        Type("void", 0),
        (("val", WORD),),
    ),
    "messagebox": intrinsic_win_api(
        "MessageBox",
        "extern int MessageBox(uint16_t Window, char *Text, char *Caption, uint16_t Type);",
        INTEGER,
        (("val", WORD), ("val", BUILTINS["pchar"]), ("val", BUILTINS["pchar"]), ("val", WORD)),
    ),
    "messagedlg": intrinsic_win_api(
        "MessageDlg",
        "extern int MessageDlg(uint8_t *Message, uint8_t DialogType, uint16_t Buttons, int32_t HelpContext);",
        INTEGER,
        (("str", STRING), ("val", BYTE), ("val", WORD), ("val", LONGINT)),
    ),
    "midioutsetvolume": intrinsic_win_api(
        "midiOutSetVolume",
        "extern uint16_t midiOutSetVolume(uint16_t Device, uint32_t Volume);",
        WORD,
        (("val", WORD), ("val", LONGINT)),
    ),
    "waveoutsetvolume": intrinsic_win_api(
        "waveOutSetVolume",
        "extern uint16_t waveOutSetVolume(uint16_t Device, uint32_t Volume);",
        WORD,
        (("val", WORD), ("val", LONGINT)),
    ),
    "waveoutgetvolume": intrinsic_win_api(
        "waveOutGetVolume",
        "extern uint16_t waveOutGetVolume(uint16_t Device, int32_t *Volume);",
        WORD,
        (("val", WORD), ("ref", LONGINT)),
    ),
    "entercriticalsection": intrinsic_win_api(
        "EnterCriticalSection",
        "extern void EnterCriticalSection(void *Cs);",
        Type("void", 0),
        (("ref", POINTER),),
    ),
    "leavecriticalsection": intrinsic_win_api(
        "LeaveCriticalSection",
        "extern void LeaveCriticalSection(void *Cs);",
        Type("void", 0),
        (("ref", POINTER),),
    ),
    "initializecriticalsection": intrinsic_win_api(
        "InitializeCriticalSection",
        "extern void InitializeCriticalSection(void *Cs);",
        Type("void", 0),
        (("ref", POINTER),),
    ),
    "deletecriticalsection": intrinsic_win_api(
        "DeleteCriticalSection",
        "extern void DeleteCriticalSection(void *Cs);",
        Type("void", 0),
        (("ref", POINTER),),
    ),
    "sleep": intrinsic_win_api(
        "Sleep",
        "extern void Sleep(uint32_t Milliseconds);",
        Type("void", 0),
        (("val", LONGINT),),
    ),
    "rect": intrinsic_win_api(
        "Rect",
        "extern struct TRect Rect(int Left, int Top, int Right, int Bottom);",
        BUILTINS["trect"],
        (("val", INTEGER), ("val", INTEGER), ("val", INTEGER), ("val", INTEGER)),
    ),
    "findfirst": intrinsic_win_api(
        "FindFirst",
        "extern int FindFirst(uint8_t *Mask, uint16_t Attributes, struct TSearchRec *Search);",
        INTEGER,
        (("str", STRING), ("val", WORD), ("ref", BUILTINS["tsearchrec"])),
    ),
    "findnext": intrinsic_win_api(
        "FindNext",
        "extern int FindNext(struct TSearchRec *Search);",
        INTEGER,
        (("ref", BUILTINS["tsearchrec"]),),
    ),
    "findclose": intrinsic_win_api(
        "FindClose",
        "extern void FindClose(struct TSearchRec *Search);",
        Type("void", 0),
        (("ref", BUILTINS["tsearchrec"]),),
    ),
    # SysUtils string/directory helpers and Win32 GDI/sync APIs
    "trim": intrinsic_str_fn("Trim"),
    "uppercase": intrinsic_str_fn("UpperCase"),
    "lowercase": intrinsic_str_fn("LowerCase"),
    "extractfiledir": intrinsic_str_fn("ExtractFileDir"),
    "extractfilename": intrinsic_str_fn("ExtractFileName"),
    "extractfilepath": intrinsic_str_fn("ExtractFilePath"),
    "includetrailingpathdelimiter": intrinsic_str_fn("IncludeTrailingPathDelimiter"),
    "directoryexists": intrinsic_file_bool("DirectoryExists"),
    "forcedirectories": intrinsic_file_bool("ForceDirectories"),
    "setlength": intrinsic_setlength,
    "intersectrect": intrinsic_win_api(
        "IntersectRect",
        "extern uint8_t IntersectRect(struct TRect *Dst, struct TRect *R1, struct TRect *R2);",
        BOOLEAN,
        (("ref", BUILTINS["trect"]), ("ref", BUILTINS["trect"]), ("ref", BUILTINS["trect"])),
    ),
    "ptinrect": intrinsic_win_api(
        "PtInRect",
        "extern uint8_t PtInRect(struct TRect *R, struct TPoint Pt);",
        BOOLEAN,
        (("ref", BUILTINS["trect"]), ("val", BUILTINS["tpoint"])),
    ),
    "offsetrect": intrinsic_win_api(
        "OffsetRect",
        "extern uint8_t OffsetRect(struct TRect *R, int DX, int DY);",
        BOOLEAN,
        (("ref", BUILTINS["trect"]), ("val", INTEGER), ("val", INTEGER)),
    ),
    "inflaterect": intrinsic_win_api(
        "InflateRect",
        "extern uint8_t InflateRect(struct TRect *R, int DX, int DY);",
        BOOLEAN,
        (("ref", BUILTINS["trect"]), ("val", INTEGER), ("val", INTEGER)),
    ),
    "waitforsingleobject": intrinsic_win_api(
        "WaitForSingleObject",
        "extern uint32_t WaitForSingleObject(uint16_t Handle, uint32_t Timeout);",
        LONGINT,
        (("val", WORD), ("val", LONGINT)),
    ),
    "closehandle": intrinsic_win_api(
        "CloseHandle",
        "extern uint8_t CloseHandle(uint16_t Handle);",
        BOOLEAN,
        (("val", WORD),),
    ),
    "postmessage": intrinsic_win_api(
        "PostMessage",
        "extern uint8_t PostMessage(uint16_t Hwnd, uint16_t Msg, uint16_t WParam, int32_t LParam);",
        BOOLEAN,
        (("val", WORD), ("val", WORD), ("val", WORD), ("val", LONGINT)),
    ),
    "sendmessage": intrinsic_win_api(
        "SendMessage",
        "extern int32_t SendMessage(uint16_t Hwnd, uint16_t Msg, uint16_t WParam, int32_t LParam);",
        LONGINT,
        (("val", WORD), ("val", WORD), ("val", WORD), ("val", LONGINT)),
    ),
    "getsystemmetrics": intrinsic_win_api(
        "GetSystemMetrics",
        "extern int GetSystemMetrics(int Index);",
        INTEGER,
        (("val", INTEGER),),
    ),
    "muldiv": intrinsic_win_api(
        "MulDiv",
        "extern int MulDiv(int Number, int Numerator, int Denominator);",
        INTEGER,
        (("val", INTEGER), ("val", INTEGER), ("val", INTEGER)),
    ),
    "selectobject": intrinsic_win_api(
        "SelectObject",
        "extern uint16_t SelectObject(uint16_t DC, uint16_t Obj);",
        WORD,
        (("val", WORD), ("val", WORD)),
    ),
    "createcompatibledc": intrinsic_win_api(
        "CreateCompatibleDC",
        "extern uint16_t CreateCompatibleDC(uint16_t DC);",
        WORD,
        (("val", WORD),),
    ),
    "deletedc": intrinsic_win_api(
        "DeleteDC",
        "extern uint8_t DeleteDC(uint16_t DC);",
        BOOLEAN,
        (("val", WORD),),
    ),
    "deleteobject": intrinsic_win_api(
        "DeleteObject",
        "extern uint8_t DeleteObject(uint16_t Obj);",
        BOOLEAN,
        (("val", WORD),),
    ),
    "getdc": intrinsic_win_api(
        "GetDC",
        "extern uint16_t GetDC(uint16_t Hwnd);",
        WORD,
        (("val", WORD),),
    ),
    "releasedc": intrinsic_win_api(
        "ReleaseDC",
        "extern int ReleaseDC(uint16_t Hwnd, uint16_t DC);",
        INTEGER,
        (("val", WORD), ("val", WORD)),
    ),
}
