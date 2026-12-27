"""Delphi 1 Pascal lexer and parser: unit text -> tuple/dataclass AST.

Applies {$IFDEF}/{$IFNDEF}/{$ELSE}/{$ENDIF} while lexing (single edition); inline `asm` blocks stay raw text.
"""

from __future__ import annotations

import re
from pathlib import Path
from dataclasses import dataclass, field

KEYWORDS = frozenset(
    "and array as asm begin case class const constructor destructor dispinterface div do downto else end "
    "except exports file finally for function goto if implementation in inherited initialization inline "
    "interface is label library mod nil not object of or packed procedure program property raise record "
    "repeat resourcestring set shl shr string then to try type unit until uses var while with xor".split())
TOKEN = re.compile(r"""
    (?P<ws>\s+)
  | (?P<directive>\{\$[^}]*\}|\(\*\$.*?\*\))
  | (?P<comment>\{[^}]*\}|\(\*.*?\*\)|//[^\n]*)
  | (?P<string>(?:'(?:[^'\r\n]|'')*'|\#\$[0-9A-Fa-f]+|\#[0-9]+)+)
  | (?P<number>\$[0-9A-Fa-f]+|[0-9]+(?:\.[0-9]+)?(?:[eE][-+]?[0-9]+)?)
  | (?P<name>[A-Za-z_]\w*)
  | (?P<symbol>:=|<=|>=|<>|\.\.|\(\.|\.\)|[-+*/=<>()\[\],.;:^@])
""", re.X | re.S)
CONDITIONAL = re.compile(r"(?:\{\$|\(\*\$)(IFDEF|IFNDEF|IFOPT|IF|ELSEIF|ELSE|ENDIF|IFEND)\b\s*([^}*]*)[\}*]", re.I)
INACTIVE_SKIP = re.compile(r"\{\$[^}]*\}|\(\*\$.*?\*\)|\{[^}]*\}|\(\*.*?\*\)|//[^\n]*", re.S)
ASM_SKIP = re.compile(r"\{[^}]*\}|\(\*.*?\*\)|//[^\n]*|;[^\n]*|'[^'\r\n]*'|\"[^\"\r\n]*\"", re.S)
ADDRESS = re.compile(r"\{ ADDRESS: MAIN (0x[0-9a-fA-F]+) \}")


@dataclass(frozen=True)
class Token:
    kind: str  # name, keyword, number, string, symbol, asm, end
    text: str  # keywords and names as written; keyword kinds compare lowercased
    at: int
    address: int | None = None  # the ADDRESS comment directly before a routine header
    far: bool = False  # {$F+} in force at this token


class ParseError(Exception):
    pass


def string_value(text: str) -> str:
    """'it''s'#13#$0A -> the characters."""
    out, i = [], 0
    while i < len(text):
        if text[i] == "'":
            j = i + 1
            while j < len(text):
                if text[j] == "'" and text[j + 1:j + 2] == "'":
                    out.append("'")
                    j += 2
                elif text[j] == "'":
                    break
                else:
                    out.append(text[j])
                    j += 1
            else:
                raise ParseError(f"unterminated string literal in {text!r}")
            i = j + 1
        else:
            m = re.match(r"#(\$[0-9A-Fa-f]+|[0-9]+)", text[i:])
            if m is None:
                raise ParseError(f"invalid character literal in {text!r}")
            code = int(m.group(1)[1:], 16) if m.group(1)[0] == "$" else int(m.group(1))
            if not 0 <= code <= 0x10FFFF:
                raise ParseError(f"character code out of range in {text!r}")
            out.append(chr(code))
            i += m.end()
    return "".join(out)


SWITCHES = re.compile(r"^(?:\{\$|\(\*\$)([A-Za-z][+-](?:\s*,\s*[A-Za-z][+-])*)(?=[\s}*])")
FAR_SWITCH = re.compile(r"\bF([+-])", re.I)
INCLUDE = re.compile(r"(?:\{\$|\(\*\$)(?:I|INCLUDE)\s+('[^'}\r\n]+'|\"[^\"}\r\n]+\"|[^\s}*]+)\s*(?:\}|\*\))", re.I)


def _resolve_include(name: str, directory: Path) -> Path | None:
    """Resolve an `{$I ...}` include path case-insensitively within `directory` or its parent."""
    rel = name.strip("'\"").replace("\\", "/")
    if not rel or Path(rel).is_absolute():
        return None
    candidates = [rel] if "." in Path(rel).name else [rel, f"{rel}.inc", f"{rel}.pas"]
    allowed = (directory.resolve(), directory.parent.resolve())
    for base in allowed:
        for cand in candidates:
            cur = base
            for part in Path(cand).parts:
                if part in ("", "."):
                    continue
                if part == "..":
                    cur = cur.parent
                    continue
                nxt = cur / part
                if nxt.exists():
                    cur = nxt
                    continue
                if not cur.is_dir():
                    cur = None
                    break
                low = part.lower()
                cur = next((e for e in cur.iterdir() if e.name.lower() == low), None)
                if cur is None:
                    break
            if cur is not None and cur.is_file():
                resolved = cur.resolve()
                if any(resolved.is_relative_to(root) for root in allowed):
                    return resolved
    return None


def _find_asm_end(text: str, start: int) -> int | None:
    """Find the closing `end` keyword of an `asm` block, skipping comments, strings, and `@end` labels."""
    i = start
    n = len(text)
    while i < n:
        skip = ASM_SKIP.match(text, i)
        if skip:
            i = skip.end()
            continue
        ch = text[i]
        if ch in ("e", "E") and text[i:i + 3].lower() == "end":
            prev = text[i - 1] if i > 0 else ""
            nxt = text[i + 3] if i + 3 < n else ""
            if not (prev.isalnum() or prev in ("_", "@", ".")) and not (nxt.isalnum() or nxt == "_"):
                return i
        i += 1
    return None


def _lex_into(
    text: str,
    defines: frozenset[str],
    directory: Path | None,
    state: list[bool],
    included: frozenset[Path],
) -> list[Token]:
    eof = text.find("\x1a")
    if eof >= 0:
        text = text[:eof]
    out: list[Token] = []
    # per open conditional: [any_arm_taken, current_arm_active, seen_else]
    active: list[list[bool]] = []
    pending: int | None = None
    i = 0
    while i < len(text):
        is_active = all(frame[1] for frame in active)
        if not is_active:
            m_skip = INACTIVE_SKIP.match(text, i)
            if not m_skip:
                i += 1
                continue
            value = m_skip.group()
            start_pos = m_skip.start()
            i = m_skip.end()
            c = CONDITIONAL.match(value)
            if c:
                verb = c.group(1).upper()
                if verb in ("IFDEF", "IFNDEF", "IF", "IFOPT"):
                    active.append([True, False, False])
                elif verb == "ELSEIF":
                    if not active or active[-1][2]:
                        raise ParseError(f"offset {start_pos}: unmatched {value}")
                    active[-1][1] = False
                elif verb == "ELSE":
                    if not active or active[-1][2]:
                        raise ParseError(f"offset {start_pos}: unmatched {value}")
                    active[-1][2] = True
                    outer_active = all(frame[1] for frame in active[:-1])
                    take = outer_active and not active[-1][0]
                    active[-1][1] = take
                    if take:
                        active[-1][0] = True
                else:
                    if not active:
                        raise ParseError(f"offset {start_pos}: unmatched {value}")
                    active.pop()
            continue
        m = TOKEN.match(text, i)
        if not m:
            raise ParseError(f"offset {i}: cannot lex {text[i:i + 20]!r}")
        kind, value = m.lastgroup, m.group()
        if kind == "symbol" and value == "(" and text[i:i + 2] == "(*":
            raise ParseError(f"offset {i}: unterminated comment")
        i = m.end()
        if kind == "directive":
            c = CONDITIONAL.match(value)
            if c:
                verb = c.group(1).upper()
                arg = c.group(2).strip()
                if verb in ("IFDEF", "IFNDEF"):
                    sym = arg.split()[0].upper() if arg else ""
                    cond = (sym in defines) == (verb == "IFDEF")
                    active.append([cond, cond, False])
                elif verb in ("IF", "IFOPT"):
                    active.append([False, False, False])
                elif verb == "ELSEIF":
                    if not active or active[-1][2]:
                        raise ParseError(f"offset {m.start()}: unmatched {value}")
                    active[-1][1] = False
                elif verb == "ELSE":
                    if not active or active[-1][2]:
                        raise ParseError(f"offset {m.start()}: unmatched {value}")
                    active[-1][2] = True
                    take = not active[-1][0]
                    active[-1][1] = take
                    if take:
                        active[-1][0] = True
                else:
                    if not active:
                        raise ParseError(f"offset {m.start()}: unmatched {value}")
                    active.pop()
            elif (inc := INCLUDE.fullmatch(value)) and directory is not None:
                path = _resolve_include(inc.group(1), directory)
                if path is None:
                    raise FileNotFoundError(str(directory / inc.group(1)))
                if path in included:
                    raise ParseError(f"offset {m.start()}: cyclic include {inc.group(1)}")
                out += _lex_into(path.read_bytes().decode("latin-1"), defines, path.parent, state, included | {path})
            elif sw := SWITCHES.match(value):
                for fm in FAR_SWITCH.finditer(sw.group(1)):
                    state[0] = fm.group(1) == "+"
            continue
        if kind == "comment":
            a = ADDRESS.fullmatch(value)
            if a:
                pending = int(a.group(1), 16)
            continue
        if kind == "ws":
            continue
        if kind == "name" and value.lower() in KEYWORDS:
            kind = "keyword"
            if value.lower() == "asm":
                end_pos = _find_asm_end(text, i)
                if end_pos is None:
                    raise ParseError(f"offset {m.start()}: unterminated asm block")
                out.append(Token("asm", text[i:end_pos], m.start()))
                i = end_pos
                continue
        assert kind is not None
        address = pending if kind == "keyword" and value.lower() in ROUTINE_WORDS else None
        if address is not None:
            pending = None
        out.append(Token(kind, value, m.start(), address, state[0]))
    if active:
        raise ParseError("unterminated conditional directive")
    return out


def lex(text: str, defines: frozenset[str] = frozenset(), directory: Path | None = None) -> list[Token]:
    norm_defines = frozenset(d.upper() for d in defines)
    out = _lex_into(text, norm_defines, directory, [False], frozenset())
    out.append(Token("end", "", len(text)))
    return out


ROUTINE_WORDS = frozenset(("procedure", "function", "constructor", "destructor"))


# ---- tree -------------------------------------------------------------------------------------

@dataclass
class Param:
    names: list[str]
    type: object  # a type node or None (untyped var/const/out)
    mode: str  # "", "var", "const", "out"
    default: object = None


@dataclass
class Header:
    kind: str  # procedure, function, constructor, destructor
    name: str  # dotted for methods
    params: list[Param]
    result: object
    directives: list[str]
    far_switch: bool = False  # {$F+} in force at the header


@dataclass
class Routine:
    header: Header
    address: int | None
    decls: list[object]
    body: object  # ("block", stmts) or ("asm", text) or None (forward/external)
    start: int = 0


@dataclass
class Unit:
    name: str
    interface: list[object] = field(default_factory=list)
    implementation: list[object] = field(default_factory=list)
    uses: list[str] = field(default_factory=list)
    interface_uses: list[str] = field(default_factory=list)
    init: object = None


# Types: ("name", n) ("pointer", t) ("array", [(lo, hi)], t) ("record", fields, packed) ("class", parent,
# members, kind) ("set", t) ("string", size) ("enum", names) ("range", lo, hi) ("proc", header, of_object)
# ("file", t). A record field list is [(names, type)], variant parts flattened as ("variant", tag, arms).
# Declarations: ("const", name, type, expr) ("type", name, type) ("var", names, type, absolute, init)
# ("label", names) and Routine / Header (interface or forward).
# Expressions: ("num", v) ("str", s) ("name", n) ("nil",) ("field", e, n) ("index", e, [i]) ("deref", e)
# ("call", e, [args]) ("addr", e) ("un", op, e) ("bin", op, l, r) ("set", [elems]) ("range", lo, hi)
# ("inherited", name or None)
# Statements: ("assign", l, r) ("expr", e) ("block", [s]) ("if", c, t, e) ("while", c, s) ("repeat", [s], c)
# ("for", var, a, dir, b, s) ("case", e, [([labels], s)], else) ("with", [e], s) ("try", [s], kind, handler)
# ("raise", e) ("goto", l) ("label", l, s) ("asm", text) ("empty",)


class Parser:
    def __init__(self, tokens: list[Token]) -> None:
        self.t, self.i = tokens, 0

    # ---- token helpers
    def peek(self, k: int = 0) -> Token:
        return self.t[min(self.i + k, len(self.t) - 1)]

    def at(self, *words: str) -> bool:
        tok = self.peek()
        return tok.kind in ("keyword", "symbol", "name") and tok.text.lower() in words

    def take(self) -> Token:
        if self.i >= len(self.t) or self.t[self.i].kind == "end":
            tok = self.peek()
            raise ParseError(f"offset {tok.at}: unexpected end of input")
        tok = self.t[self.i]
        self.i += 1
        return tok

    def accept(self, *words: str) -> Token | None:
        return self.take() if self.at(*words) else None

    def expect(self, word: str) -> Token:
        if not self.at(word):
            tok = self.peek()
            raise ParseError(f"offset {tok.at}: expected {word!r}, found {tok.text!r}")
        return self.take()

    def ident(self) -> str:
        tok = self.peek()
        # directive words (read, write, name, index, ...) are plain names; a few keywords are field names
        if tok.kind == "name" or (tok.kind == "keyword" and tok.text.lower() in ("string", "file")):
            self.i += 1
            return tok.text
        raise ParseError(f"offset {tok.at}: expected a name, found {tok.text!r}")

    def dotted(self) -> str:
        parts = [self.ident()]
        while self.at(".") and self.peek(1).kind == "name":
            self.take()
            parts.append(self.ident())
        return ".".join(parts)

    # ---- units
    def unit(self) -> Unit:
        if self.accept("program", "library"):
            name = self.ident()
            if self.accept("("):
                self.names()
                self.expect(")")
            self.expect(";")
            u = Unit(name)
            if self.accept("uses"):
                u.uses = self.uses_list()
            u.implementation = self.decls(top=True)
            if self.at("begin"):
                u.init = self.block()
            elif self.accept("end"):
                u.init = ("block", [])
            self.expect(".")
            return u
        if self.at("uses", "const", "type", "var", "label", "begin", *ROUTINE_WORDS):
            u = Unit("Program")
            if self.accept("uses"):
                u.uses = self.uses_list()
            u.implementation = self.decls(top=True)
            u.init = self.block()
            self.expect(".")
            return u
        self.expect("unit")
        u = Unit(self.ident())
        self.expect(";")
        self.expect("interface")
        if self.accept("uses"):
            u.uses = self.uses_list()
            u.interface_uses = list(u.uses)
        u.interface = self.decls(top=True, interface=True)
        self.expect("implementation")
        if self.accept("uses"):
            u.uses += self.uses_list()
        u.implementation = self.decls(top=True)
        if self.at("begin"):
            u.init = self.block()
        elif self.accept("initialization"):
            u.init = ("block", self.stmts("finalization", "end"))
            if self.accept("finalization"):
                self.stmts("end")
            self.expect("end")
        else:
            self.expect("end")
        self.expect(".")
        return u

    def uses_list(self) -> list[str]:
        names = [self.ident()]
        if self.accept("in"):
            if self.peek().kind != "string":
                tok = self.peek()
                raise ParseError(f"offset {tok.at}: expected string path after 'in', found {tok.text!r}")
            self.take()
        while self.accept(","):
            names.append(self.ident())
            if self.accept("in"):
                if self.peek().kind != "string":
                    tok = self.peek()
                    raise ParseError(f"offset {tok.at}: expected string path after 'in', found {tok.text!r}")
                self.take()
        self.expect(";")
        return names

    def decls(self, top: bool = False, interface: bool = False) -> list[object]:
        out: list[object] = []
        while True:
            if self.accept("const", "resourcestring"):
                while self.peek().kind == "name":
                    name = self.ident()
                    typ = self.type_() if self.accept(":") else None
                    self.expect("=")
                    out.append(("const", name, typ, self.typed_const() if typ is not None else self.expr()))
                    self.expect(";")
            elif self.accept("exports"):
                while not self.at(";") and self.peek().kind != "end":
                    self.take()
                self.accept(";")
            elif self.accept("type"):
                while self.peek().kind == "name":
                    name = self.ident()
                    self.expect("=")
                    out.append(("type", name, self.type_()))
                    self.expect(";")
            elif self.accept("var"):
                while self.peek().kind == "name":
                    names = self.names()
                    self.expect(":")
                    typ = self.type_()
                    absolute = init = None
                    if self.peek().kind == "name" and self.peek().text.lower() == "absolute":
                        self.take()
                        absolute = self.expr()
                        if self.accept(":"):
                            absolute = ("segofs", absolute, self.expr())
                    if self.accept("="):
                        init = self.typed_const()
                    out.append(("var", names, typ, absolute, init))
                    self.expect(";")
            elif self.accept("label"):
                labels = []
                while True:
                    if self.peek().kind not in ("name", "number"):
                        tok = self.peek()
                        raise ParseError(f"offset {tok.at}: expected label, found {tok.text!r}")
                    labels.append(self.take().text)
                    if not self.accept(","):
                        break
                self.expect(";")
                out.append(("label", labels))
            elif self.at(*ROUTINE_WORDS) or self.at("class") and self.peek(1).text.lower() in ROUTINE_WORDS:
                self.accept("class")
                tok = self.peek()
                header = self.header()
                if interface:
                    out.append(header)
                    continue
                low = [d.lower() for d in header.directives]
                if "forward" in low or "external" in low or any(d.startswith("external") for d in low):
                    out.append(header)
                    continue
                inner = self.decls()
                if self.peek().kind == "asm":
                    body = ("asm", self.take().text)
                    self.expect("end")
                else:
                    body = self.block()
                self.expect(";")
                out.append(Routine(header, tok.address, inner, body, tok.at))
            else:
                return out

    def names(self) -> list[str]:
        names = [self.ident()]
        while self.accept(","):
            names.append(self.ident())
        return names

    def header(self) -> Header:
        start = self.take()
        kind = start.text.lower()
        name = self.dotted()
        params = self.params()
        result = None
        if self.accept(":"):
            result = self.type_()
        self.expect(";")
        directives = []
        while self.peek().kind in ("name", "keyword") and self.peek().text.lower() in (
                "far", "near", "export", "assembler", "forward", "external", "virtual", "dynamic", "override",
                "abstract", "cdecl", "pascal", "stdcall", "register", "safecall", "overload", "reintroduce",
                "message", "interrupt", "inline", "dispid") and self.peek(1).text not in (":", ","):
            word = self.take().text.lower()
            if word == "external":
                while not self.at(";"):
                    self.take()
            elif word in ("message", "dispid"):
                self.expr()
            elif word in ("virtual", "dynamic") and not self.at(";"):
                self.expr()
            directives.append(word)
            self.expect(";")
        return Header(kind, name, params, result, directives, start.far)

    def params(self) -> list[Param]:
        out: list[Param] = []
        if not self.accept("("):
            return out
        while not self.accept(")"):
            if self.at("var", "const") or (self.at("out") and self.peek(1).kind == "name"):
                mode = self.take().text.lower()
            else:
                mode = ""
            names = self.names()
            typ = None
            if self.accept(":"):
                if self.accept("array"):
                    self.expect("of")
                    typ = ("open", ("name", "const") if self.accept("const") else self.type_())
                else:
                    typ = self.type_()
            default = self.expr() if self.accept("=") else None
            out.append(Param(names, typ, mode, default))
            self.accept(";")
        return out

    # ---- types
    def type_(self) -> object:
        packed = self.accept("packed") is not None
        if self.accept("^"):
            return ("pointer", self.type_())
        if self.accept("array"):
            dims = []
            if self.at("[", "(."):
                close = "]" if self.take().text == "[" else ".)"
                while True:
                    dims.append(self.simple_type())
                    if not self.accept(","):
                        break
                self.expect(close)
            self.expect("of")
            return ("array", dims, self.type_())
        if self.accept("record"):
            fields = self.field_list("end")
            self.expect("end")
            return ("record", fields, packed)
        if self.at("class", "object", "interface", "dispinterface") and not (
            self.peek().text.lower() == "class" and self.peek(1).text.lower() == "of"
        ):
            kind = self.take().text.lower()
            if kind in ("class", "interface", "dispinterface") and self.at(";"):
                return ("forward_class",)
            parent = None
            if self.accept("("):
                parent = self.dotted()
                while self.accept(","):
                    self.dotted()
                self.expect(")")
            if kind in ("interface", "dispinterface") and self.accept("["):
                self.expr()
                self.expect("]")
            members = [] if self.at(";") else self.class_members()  # `class(Exception);`
            return ("class", parent, members, "object" if kind == "object" else "class")
        if self.at("class"):
            self.take()
            self.expect("of")
            return ("classref", self.dotted())
        if self.accept("set"):
            self.expect("of")
            return ("set", self.simple_type())
        if self.accept("file"):
            return ("file", self.type_() if self.accept("of") else None)
        if self.accept("string"):
            if self.at("[", "(."):
                close = "]" if self.take().text == "[" else ".)"
                size = self.expr()
                self.expect(close)
                return ("string", size)
            return ("string", ("num", 255))
        if self.at("procedure", "function"):
            kind = self.take().text.lower()
            params = self.params()
            result = self.type_() if kind == "function" and self.accept(":") else None
            of_object = False
            if self.accept("of"):
                self.expect("object")
                of_object = True
            directives: list[str] = []
            convs = ("cdecl", "pascal", "stdcall", "register", "safecall", "far", "near")
            while (self.peek().kind in ("name", "keyword") and self.peek().text.lower() in convs
                   and self.peek(1).text not in (":", ",", "=")) or (
                    self.at(";") and self.peek(1).kind in ("name", "keyword")
                    and self.peek(1).text.lower() in convs
                    and self.peek(2).text not in (":", ",", "=")):
                self.accept(";")
                directives.append(self.take().text.lower())
            return ("proc", Header(kind, "", params, result, directives), of_object)
        return self.simple_type()

    def simple_type(self) -> object:
        if self.at("(") and not self.at_range():
            self.take()
            names = self.names()
            self.expect(")")
            return ("enum", names)
        if self.peek().kind == "name" and not self.at_range():
            return ("name", self.dotted())
        lo = self.expr()
        self.expect("..")
        return ("range", lo, self.expr())

    def at_range(self) -> bool:
        """Is the name at the cursor the start of a constant `lo..hi` range rather than a type name."""
        depth, k = 0, 0
        while True:
            tok = self.peek(k)
            if tok.kind == "end":
                return False
            text = tok.text
            if text in ("(", "[", "(."):
                depth += 1
            elif text in (")", "]", ".)"):
                if depth == 0:
                    return False
                depth -= 1
            elif depth == 0 and text == "..":
                return True
            elif depth == 0 and text in (";", ",", "=", "of") or tok.kind == "keyword" and text.lower() in ("of", "end"):
                return False
            k += 1

    def field_list(self, stop: str) -> list[object]:
        out: list[object] = []
        while not self.at(stop, ")"):
            if self.accept("case"):
                tag = self.dotted()
                tag_type = None
                if self.accept(":"):
                    tag_type = ("name", self.dotted())
                else:
                    tag_type, tag = ("name", tag), None
                self.expect("of")
                arms = []
                while not self.at(stop, ")"):
                    labels = [self.expr()]
                    while self.accept(","):
                        labels.append(self.expr())
                    self.expect(":")
                    self.expect("(")
                    arms.append(self.field_list(")"))
                    self.expect(")")
                    self.accept(";")
                out.append(("variant", tag, tag_type, arms))
                continue
            names = self.names()
            self.expect(":")
            out.append((names, self.type_()))
            if not self.accept(";"):
                break
        return out

    def class_members(self) -> list[object]:
        out: list[object] = []
        while not self.accept("end"):
            if self.peek().kind == "name" and self.peek().text.lower() in ("private", "public", "published", "protected"):
                self.take()
                continue
            if self.at("class") and self.peek(1).text.lower() in ROUTINE_WORDS:
                self.take()
            if self.at(*ROUTINE_WORDS):
                out.append(self.header())
                continue
            if self.accept("property"):
                name = self.ident()
                typ = None
                if self.accept("["):
                    while not self.accept("]"):
                        self.take()
                if self.accept(":"):
                    typ = ("name", self.dotted())
                spec = {}
                while not self.at(";"):
                    word = self.take().text.lower()
                    if word in ("read", "write", "stored", "default", "index", "dispid"):
                        spec[word] = self.expr() if word in ("default", "index", "dispid") else self.dotted() \
                            if self.peek().kind == "name" else self.take().text
                    else:
                        spec[word] = True
                self.expect(";")
                if self.peek().kind == "name" and self.peek().text.lower() == "default" and self.peek(1).text == ";":
                    self.take()
                    self.expect(";")
                out.append(("property", name, typ, spec))
                continue
            names = self.names()
            self.expect(":")
            out.append(("field", names, self.type_()))
            self.expect(";")
        return out

    def typed_const(self) -> object:
        if self.at("("):
            # an array or record constant; tell apart from a parenthesized expression by lookahead
            save = self.i
            self.take()
            if self.accept(")"):
                return ("recconst", [])  # `packed record end = ()`
            if (self.peek().kind == "name" or (self.peek().kind == "keyword" and self.peek().text.lower() in ("string", "file"))) \
                    and self.peek(1).text == ":":
                fields = []
                while not self.accept(")"):
                    name = self.ident()
                    self.expect(":")
                    fields.append((name, self.typed_const()))
                    self.accept(";")
                return ("recconst", fields)
            self.i = save
            try:
                return self.expr()
            except ParseError:
                self.i = save
            self.take()
            items = [self.typed_const()]
            while self.accept(","):
                items.append(self.typed_const())
            self.expect(")")
            return ("arrconst", items)
        return self.expr()

    # ---- statements
    def block(self) -> object:
        self.expect("begin")
        stmts = self.stmts("end")
        self.expect("end")
        return ("block", stmts)

    def stmts(self, *stops: str) -> list[object]:
        out = [self.stmt()]
        while self.accept(";"):
            out.append(self.stmt())
        if not self.at(*stops):
            tok = self.peek()
            raise ParseError(f"offset {tok.at}: expected ; or {stops}, found {tok.text!r}")
        return [s for s in out if s != ("empty",)]

    def stmt(self) -> object:
        tok = self.peek()
        if tok.kind == "number" and self.peek(1).text == ":":
            self.take()
            self.take()
            return ("label", tok.text, self.stmt())
        if tok.kind == "name" and self.peek(1).text == ":" and self.peek(2).text != "=":
            self.take()
            self.take()
            return ("label", tok.text, self.stmt())
        if tok.kind == "asm":
            self.take()
            self.expect("end")
            return ("asm", tok.text)
        if self.at("begin"):
            return self.block()
        if self.accept("if"):
            cond = self.expr()
            self.expect("then")
            then = self.stmt()
            other = self.stmt() if self.accept("else") else None
            return ("if", cond, then, other)
        if self.accept("while"):
            cond = self.expr()
            self.expect("do")
            return ("while", cond, self.stmt())
        if self.accept("repeat"):
            body = self.stmts("until")
            self.expect("until")
            return ("repeat", body, self.expr())
        if self.accept("for"):
            var = self.designator()
            self.expect(":=")
            a = self.expr()
            if not self.at("to", "downto"):
                tok = self.peek()
                raise ParseError(f"offset {tok.at}: expected 'to' or 'downto', found {tok.text!r}")
            direction = self.take().text.lower()
            b = self.expr()
            self.expect("do")
            return ("for", var, a, direction, b, self.stmt())
        if self.accept("case"):
            e = self.expr()
            self.expect("of")
            arms, other = [], None
            while not self.at("end", "else"):
                labels = [self.case_label()]
                while self.accept(","):
                    labels.append(self.case_label())
                self.expect(":")
                arms.append((labels, self.stmt()))
                if not self.accept(";"):
                    break
            if self.accept("else"):
                other = ("block", self.stmts("end"))
            self.expect("end")
            return ("case", e, arms, other)
        if self.accept("with"):
            subjects = [self.expr()]
            while self.accept(","):
                subjects.append(self.expr())
            self.expect("do")
            return ("with", subjects, self.stmt())
        if self.accept("try"):
            body = self.stmts("except", "finally")
            kind = self.take().text.lower()
            if kind == "except" and self.at("on") and self.peek(1).kind == "name":
                handler: list[object] = []
                while self.accept("on"):
                    first = self.dotted()
                    if self.accept(":"):
                        var_name, exc_type = first, self.dotted()
                    else:
                        var_name, exc_type = None, first
                    self.expect("do")
                    handler.append(("on", var_name, exc_type, self.stmt()))
                    self.accept(";")
                if self.accept("else"):
                    handler.append(("else", self.stmts("end")))
            else:
                handler = self.stmts("end") if not self.at("end") else []
            self.expect("end")
            return ("try", body, kind, handler)
        if self.accept("raise"):
            if self.at(";", "end", "else", "until", "except", "finally") or (
                self.at("finalization") and self.peek(1).text not in (":=", "(", ".", "^", "[", "(.")
            ):
                return ("raise", None)
            exc = self.expr()
            if self.peek().kind == "name" and self.peek().text.lower() == "at":
                self.take()
                self.expr()
            return ("raise", exc)
        if self.accept("goto"):
            if self.peek().kind not in ("name", "number"):
                tok = self.peek()
                raise ParseError(f"offset {tok.at}: expected label, found {tok.text!r}")
            return ("goto", self.take().text)
        if self.at(";", "end", "until", "else", "except", "finally") or (
            self.at("finalization") and self.peek(1).text not in (":=", "(", ".", "^", "[", "(.")
        ):
            return ("empty",)
        left = ("addr", self.designator()) if self.accept("@") else self.designator()
        if self.accept(":="):
            return ("assign", left, self.expr())
        return ("expr", left)

    def case_label(self) -> object:
        lo = self.expr()
        if self.accept(".."):
            return ("range", lo, self.expr())
        return lo

    # ---- expressions
    def expr(self) -> object:
        left = self.simple()
        while self.at("=", "<>", "<", ">", "<=", ">=", "in", "is"):
            op = self.take().text.lower()
            left = ("bin", op, left, self.simple())
        return left

    def simple(self) -> object:
        if self.at("-", "+"):
            op = self.take().text
            left = self.term()
            left = ("un", op, left) if op == "-" else left
        else:
            left = self.term()
        while self.at("+", "-", "or", "xor"):
            op = self.take().text.lower()
            left = ("bin", op, left, self.term())
        return left

    def term(self) -> object:
        left = self.factor()
        while self.at("*", "/", "div", "mod", "and", "shl", "shr", "as"):
            op = self.take().text.lower()
            left = ("bin", op, left, self.factor())
        return left

    def factor(self) -> object:
        tok = self.peek()
        if tok.kind == "number":
            self.take()
            text = tok.text
            return ("num", int(text[1:], 16) if text[0] == "$" else float(text) if "." in text or "e" in text.lower() else int(text))
        if tok.kind == "string":
            self.take()
            return ("str", string_value(tok.text))
        if self.accept("not"):
            return ("un", "not", self.factor())
        if self.accept("-"):
            return ("un", "-", self.factor())
        if self.accept("+"):
            return self.factor()
        if self.accept("@"):
            return ("addr", ("addr", self.designator()) if self.accept("@") else self.designator())
        if self.accept("nil"):
            return self.postfix(("nil",))
        if self.at("[", "(."):
            close = "]" if self.take().text == "[" else ".)"
            elems = []
            while not self.at(close):
                lo = self.expr()
                elems.append(("range", lo, self.expr()) if self.accept("..") else lo)
                if not self.accept(",") and not self.at(close):
                    tok = self.peek()
                    raise ParseError(f"offset {tok.at}: expected ',' or {close!r}, found {tok.text!r}")
            self.expect(close)
            return ("set", elems)
        if self.accept("("):
            e = self.expr()
            self.expect(")")
            return self.postfix(e)
        return self.designator()

    def designator(self) -> object:
        if self.accept("inherited"):
            name = self.ident() if self.peek().kind == "name" else None
            return self.postfix(("inherited", name))
        if self.accept("("):
            e = self.expr()
            self.expect(")")
            return self.postfix(e)
        if self.at("string"):
            self.take()
            return self.postfix(("name", "string"))
        return self.postfix(("name", self.ident()))

    def postfix(self, e: object) -> object:
        while True:
            if self.accept("."):
                e = ("field", e, self.ident())
            elif self.accept("^"):
                e = ("deref", e)
            elif self.at("[", "(."):
                close = "]" if self.take().text == "[" else ".)"
                first = self.expr()
                if self.accept(":"):
                    idx = [("segofs", first, self.expr())]
                else:
                    idx = [first]
                    while self.accept(","):
                        idx.append(self.expr())
                self.expect(close)
                e = ("index", e, idx)
            elif self.accept("("):
                args = []
                while not self.accept(")"):
                    a = self.expr()
                    if self.accept(":"):  # Str(X:Width) formatting
                        a = ("width", a, self.expr())
                        if self.accept(":"):
                            a = ("width", a, self.expr())
                    args.append(a)
                    if not self.accept(",") and not self.at(")"):
                        tok = self.peek()
                        raise ParseError(f"offset {tok.at}: expected ',' or ')', found {tok.text!r}")
                e = ("call", e, args)
            else:
                return e


def parse(text: str, defines: frozenset[str] = frozenset(), directory: Path | None = None) -> Unit:
    """directory: where {$I} files are read from (src/main holds a copy of each src/data include)."""
    return Parser(lex(text, defines, directory)).unit()


def routines(unit: Unit) -> list[Routine]:
    return [d for d in unit.implementation if isinstance(d, Routine)]
