"""Lower C `switch` statements to Delphi `case` compare chains on AL/AX:

    switch (E) { case 1: case 2: S break; default: T }  ->  { _AX = E; if (_AX == 1 || _AX == 2) { S } else { T } }

Kept as `switch` when >=5 labels fill >=half their range (table dispatch), an arm falls through or exits
mid-arm, `default` is not last, or a single label is 0/empty. Selector type sets register width (cast if unclear);
range labels (`case 'A' ... 'Z':`) never use a table and respect selector signedness.
"""
from __future__ import annotations

import ast
import operator
import re
from bisect import bisect_left, bisect_right
from collections.abc import Callable, Iterator

from pas2bcc.loops import bracket_pairs, closing, masked

SWITCH = re.compile(r"\bswitch \(")
LABEL = re.compile(r"[\s\\]*(?:case\b([^:?]*)|(default)[\s\\]*):(?!:)")
WIDTHS = {"uint8_t": "_AL", "int8_t": "_AL", "char": "_AL", "uint16_t": "_AX", "int16_t": "_AX", "int": "_AX"}
_COMMENT_RE = re.compile(r"/\*.*?\*/", re.S)
_STMT_DELIM = re.compile(r"[;{}]")
_IDENT_RE = re.compile(r"\b[A-Za-z_]\w*")
_WORD_RE = re.compile(r"\w+")
_MEMBER_STEP = re.compile(r"\s*(?:\.|->)\s*(\w+)")
_CAST_RE = re.compile(r"\(\s*(?:const\s+)?(?:(?:struct|union)\s+)?(\w+)(?:[\s*]|NEAR|FAR|\(\*\)|\[[^\]]*\])*\)\s*(?=[\w(*&])")
_OP_CHARS = re.compile(r"[-+*/%&|<>]")
_OFFSET_RE = re.compile(r" [-+] ")
_MACRO_DEF = re.compile(r"^#define (\w+)(\(([^)]*)\))? *((?:[^\n]*\\\n)*[^\n]*)", re.M)
_PREPROC_LINE = re.compile(r"^#(?:[^\n]*\\\n)*[^\n]*", re.M)
_VALUE_DEF = re.compile(r"^#define (\w+) +([^\n]*[^\\\n])$", re.M)
_STRUCT_HEAD = re.compile(r"\b(?:struct|union)\b[\s\w]*$")
_STRUCT_TAG = re.compile(r"\b(struct|union)\s*(\w*)\s*$")
_DECL_HEAD = re.compile(r"[\s*]*((?:\w+\s+)*?)(\w+)\b(?=[\s*][\s*(]*\w)")
_DECL_PART = re.compile(r"[\s*(]*(\w+)\s*(?:$|[=;)\[(])")
_NOISE_RE = re.compile(r"\b(?:const|extern|static|NEAR|FAR|CDECL|volatile|far|near|typedef|struct|union)\b")
_NON_NEWLINE = re.compile(r"[^\n]")
_KEYWORDS = frozenset({"return", "else", "goto", "case", "do", "if", "while", "for", "switch"})

OPERATORS: dict[type[ast.operator], Callable[[int, int], int]] = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul,
                                                                ast.Div: operator.floordiv, ast.BitOr: operator.or_, ast.LShift: operator.lshift}


def constant(label: str, macros: dict[str, str], _seen: frozenset[str] = frozenset()) -> int:
    """The value of a `case` label: numbers, characters, macros of those, and sums and products."""
    def value(node: ast.expr) -> int:
        if isinstance(node, ast.Constant):
            if isinstance(node.value, bool):
                raise ValueError(f"case {label}: not a constant")
            if isinstance(node.value, int):
                return node.value
            if isinstance(node.value, str) and len(node.value) == 1:
                return ord(node.value)
            raise ValueError(f"case {label}: not a constant")
        if isinstance(node, ast.Name) and node.id in macros:
            if node.id in _seen:
                raise ValueError(f"case {label}: recursive macro {node.id}")
            return constant(macros[node.id], macros, _seen | {node.id})
        if isinstance(node, ast.BinOp) and type(node.op) in OPERATORS:
            lhs, rhs = value(node.left), value(node.right)
            if isinstance(node.op, ast.Div) and rhs == 0:
                raise ValueError(f"case {label}: division by zero")
            return OPERATORS[type(node.op)](lhs, rhs)
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -value(node.operand)
        raise ValueError(f"case {label}: not a constant")
    cleaned = re.sub(r"(\b(?:0x[0-9A-Fa-f]+|\d+))[uUlL]+\b", r"\1", masked_comments(label)).strip()
    if re.search(r'(?<!\')"', cleaned):
        raise ValueError(f"case {label}: not a constant")
    return value(ast.parse(cleaned, mode="eval").body)


def masked_comments(text: str) -> str:
    return _COMMENT_RE.sub(" ", text) if "/*" in text else text


def uses_table(labels: list[int]) -> bool:
    """Whether Delphi 1 compiles a `case` with these labels as a jump table."""
    return len(labels) >= 5 and 2 * len(labels) >= max(labels) - min(labels) + 1


def joined(text: str) -> str:
    return " ".join(text.replace("\\\n", " ").split()).replace("] [", "][")  # a macro may break its line there


def outer(blank: str) -> str:
    """blank with everything inside brackets removed from sight, at the same offsets."""
    if "(" not in blank and "[" not in blank and "{" not in blank:
        return blank
    depth, out = 0, []
    for ch in blank:
        if ch in ")]}" and depth > 0:
            depth -= 1
        out.append(ch if not depth or ch == "\n" else " ")
        depth += ch in "([{"
    return "".join(out)


class Kind(str):
    """The name of a declared name's type, and how many subscripts reach it."""
    levels = 0


class Types:
    """The types a flattened C file declares: enough to find the width of a `switch` selector."""

    NOISE = frozenset({"const", "extern", "static", "NEAR", "FAR", "CDECL", "volatile", "far", "near", "typedef"})

    def __init__(self, text: str) -> None:
        self.blank = masked(text)
        self.macros: list[tuple[int, str, list[str] | None, tuple[str, int]]] = [
            (m.start(), m[1], [x.strip() for x in m[3].split(",")] if m[2] else None, (joined(masked_comments(m[4])), len(m[0])))
            for m in _MACRO_DEF.finditer(text)]
        self.macros_by_name: dict[str, list[tuple[int, str, list[str] | None, tuple[str, int]]]] = {}
        for macro in self.macros:
            self.macros_by_name.setdefault(macro[1], []).append(macro)
        code = _PREPROC_LINE.sub(lambda m: " " * len(m[0]) if "\n" not in m[0] else _NON_NEWLINE.sub(" ", m[0]), self.blank)
        self.code = code
        self._code_close = bracket_pairs(code)
        self.values = {m[1]: m[2].strip() for m in _VALUE_DEF.finditer(masked_comments(text))}
        self.structs: dict[str, dict[str, str]] = {}
        self.struct_tags: set[str] = set()
        self.globals: dict[str, str] = {}
        self.pointers: set[str] = set()
        self.levels: dict[str, int] = {}  # how many subscripts a name takes to reach its type
        self.rows: dict[str, tuple[str, int]] = {}  # `typedef T Row[N];`: the type of a cell, and the subscripts to it
        self.placed: dict[int, int] = {}
        self.routines: list[tuple[int, dict[str, str]]] = []
        self.blocks: dict[int, list[tuple[int, int, str, str]]] = {}  # routine -> (from, to, name, type) of its variables
        self.inlined: list[tuple[int, int, list[str]]] = []
        at = 0
        for m in re.finditer(r"[;{]", code):  # file scope: a declaration, or a routine with its body
            if m.start() < at:
                continue
            head = code[at:m.start()]
            if m[0] == "{" and re.search(r"\)\s*$", head):
                end = self._code_close.get(m.start())
                if end is None:
                    end = closing(code, m.start())
                opened = head.index("(")
                names = self.declared(head[:opened] + "()")
                self.globals.update(names)
                scope: dict[str, str] = {}
                for part in head[opened + 1:head.rindex(")")].split(","):
                    scope.update(self.declared(part))
                if re.match(r"\s*static\b", head):
                    self.inlined.append((m.start(), end, [*scope]))
                scope.update(self.members(code[m.start() + 1:end]))
                self.routines.append((m.start(), scope))
                self.blocks[m.start()] = self.scopes(m.start(), end)
                at = end + 1
            else:
                if m[0] == "{":
                    end = self._code_close.get(m.start())
                    if end is None:
                        end = closing(code, m.start())
                else:
                    end = m.start()
                end = code.index(";", end)
                found = self.members(code[at:end + 1])
                if re.match(r"\s*typedef\b", head):
                    for name, kind in found.items():
                        if row := re.search(rf"\b{name}((?:\[\w*\])+)", code[at:end]):
                            self.rows[name] = kind, row[1].count("[")
                        if name not in WIDTHS:
                            self.structs[name] = self.structs.get(kind, {"": kind})
                            self.struct_tags.discard(name)
                else:
                    self.globals.update(found)
                at = end + 1
        self._routine_starts = [start for start, _ in self.routines]

    def _macro_at(self, name: str, at: int) -> tuple[int, str, list[str] | None, tuple[str, int]] | None:
        cands = self.macros_by_name.get(name)
        if not cands:
            return None
        for macro in reversed(cands):
            if macro[0] < at:
                return macro
        return None

    def declared(self, statement: str) -> dict[str, str]:
        """`T *A[3], B` -> {A: T, B: T}."""
        text = _NOISE_RE.sub(" ", statement)
        words = _DECL_HEAD.match(text)
        if words is None or words[1].strip() or words[2] in _KEYWORDS:
            return {}
        rest = outer(text[words.end():]) if "(*" not in text else text[words.end():]
        parts = [(m, part) for part in rest.split(",") if (m := _DECL_PART.match(part))]
        found: dict[str, str] = {}
        for m, part in parts:
            found[m[1]] = kind = Kind(words[2])
            kind.levels = m[0].count("*") + part.count("[")
            self.levels[m[1]] = max(kind.levels, self.levels.get(m[1], 0))
            if "*" in m[0]:
                self.pointers.add(m[1])
        return found

    def scopes(self, start: int, end: int) -> list[tuple[int, int, str, str]]:
        """The variables declared in the blocks of a routine, each with the span it is known in."""
        found: list[tuple[int, int, str, str]] = []
        ends, at = [end], start + 1
        while (m := _STMT_DELIM.search(self.code, at, end)) is not None:
            if m[0] == "{" and _STRUCT_HEAD.search(self.code[at:m.start()]):
                c = self._code_close.get(m.start())
                at = self.code.index(";", c if c is not None else closing(self.code, m.start())) + 1
                continue
            if m[0] == "{":
                c = self._code_close.get(m.start())
                ends.append(c if c is not None else closing(self.code, m.start()))
            elif m[0] == "}":
                ends.pop()
            else:
                found += [(m.start(), ends[-1], name, kind) for name, kind in self.declared(self.code[at:m.start()]).items()]
            at = m.end()
        return found

    def members(self, body: str) -> dict[str, str]:
        """The names declared anywhere in body; a nested struct becomes a type of its own."""
        found: dict[str, str] = {}
        at = 0
        while m := _STMT_DELIM.search(body, at):
            head = body[at:m.start()]
            if m[0] == "{" and (tag := _STRUCT_TAG.search(head)):
                end = closing(body, m.start())
                stop = body.index(";", end)
                kind = f"struct {len(self.structs)}"
                self.structs[kind] = {}
                self.structs[kind] = self.members(body[m.start() + 1:end])
                if tag[2]:
                    self.structs[tag[2]] = self.structs[kind]
                    if tag[1] == "struct":
                        self.struct_tags.add(tag[2])
                found.update(self.declared(f"X{kind[7:]} {body[end + 1:stop]}"))
                found = {k: kind if v == f"X{kind[7:]}" else v for k, v in found.items()}
                at = stop + 1
            else:
                if m[0] == ";":
                    found.update(self.declared(head))
                at = m.end()
        return found

    def of(self, expression: str, at: int) -> str | None:
        """The type of an expression at an offset, without its pointer and array levels."""
        e = expression.strip()
        while e.startswith("(") and closing(e, 0) == len(e) - 1:
            e = e[1:-1].strip()
        if m := _CAST_RE.match(e):
            if m[1] in WIDTHS or m[1] in self.structs or m[1] in ("int32_t", "uint32_t"):
                return m[1]
        if e[:1] in ("*", "&"):
            return self.of(e[1:], at)
        if _OP_CHARS.search(outer(e).replace("->", ".")):
            return "int"
        base = _WORD_RE.match(e)
        if e.startswith("("):
            end = closing(e, 0) + 1
            inner = e[1:end - 1]
            comma = outer(inner).rfind(",")
            if comma >= 0:
                inner = inner[comma + 1:]
            offset = _OFFSET_RE.search(outer(inner))  # a pointer and a number
            kind = self.of(inner[:offset.start()] if offset else inner, at)
        elif base:
            end = base.end()
            bname = base[0]
            macro = self._macro_at(bname, at)
            if bname in ("FAR_CELL", "FAR_CELL3") and end < len(e):
                values, end = self.arguments(["Type"], e, end)  # the cell's type is an argument
                kind = values["Type"]
            elif macro and (macro[2] is None or e[end:end + 1] == "("):
                text = macro[3][0]
                if macro[2] is not None:
                    values, end = self.arguments(macro[2], e, end)
                    text = _WORD_RE.sub(lambda m: values.get(m[0], m[0]), text)
                return self.of(text + e[end:], macro[0] if re.search(rf"\b{re.escape(bname)}\b", text) else at)
            else:
                place = self.place(at)
                ridx = bisect_right(self._routine_starts, place - 1) - 1
                routine, local = self.routines[ridx] if ridx >= 0 else (0, {})
                inner = next((x[3] for x in reversed(self.blocks.get(routine, [])) if x[2] == bname and x[0] < place < x[1]), None)
                kind = inner or local.get(bname) or self.globals.get(bname)
        else:
            return None
        while end < len(e):
            if e[end] in "([":
                end = closing(e, end) + 1
            elif step := _MEMBER_STEP.match(e, end):
                kind = self.structs.get(kind or "", {}).get(step[1])
                end = step.end()
            else:
                return None
        return kind

    def expanded(self, expression: str, at: int, depth: int = 0) -> str:
        """An expression at an offset with its macros replaced."""
        if not self.macros_by_name or depth > 12:
            return expression
        blank = masked(expression)
        out: list[str] = []
        pos = last = 0
        while m := _IDENT_RE.search(blank, pos):
            name = m[0]
            macro = self._macro_at(name, at)
            if macro is None or macro[2] is not None and blank[m.end():m.end() + 1] != "(":
                pos = m.end()
                continue
            out.append(expression[last:m.start()])
            pos = m.end()
            text = macro[3][0]
            if macro[2] is not None:
                values, pos = self.arguments(macro[2], expression, pos)
                text = _WORD_RE.sub(lambda w, _v=values: _v.get(w[0], w[0]), text)
            out.append(self.expanded(text, at, depth + 1))
            last = pos
        if not out:
            return expression
        out.append(expression[last:])
        return "".join(out)

    @staticmethod
    def arguments(names: list[str], expression: str, start: int) -> tuple[dict[str, str], int]:
        """The arguments of the macro call whose bracket opens at start, by name, and the offset after it."""
        blank = masked(expression)
        close = closing(blank, start)
        inside = expression[start + 1:close]
        inside_blank = blank[start + 1:close]
        cuts = [k for k, ch in enumerate(outer(inside_blank)) if ch == ","]
        return dict(zip(names, (inside[a:b].strip() for a, b in zip([0, *(k + 1 for k in cuts)], [*cuts, len(inside)])))), close + 1

    def place(self, at: int) -> int:
        """`at` itself, or for a macro body, its first call site in a routine (where types resolve)."""
        k = bisect_left(self.macros, at, key=lambda macro: macro[0]) - 1
        if k < 0 or at >= self.macros[k][0] + self.macros[k][3][1]:
            return at
        if k not in self.placed:
            start, name, _, body = self.macros[k]
            use = re.compile(rf"\b{name}\b").search(self.blank, start + body[1])
            self.placed[k] = self.place(use.start()) if use else at
        return self.placed[k]

    def actual(self, expression: str, at: int) -> tuple[str, int]:
        """An expression in a macro with the arguments of the macro's first use, and the place of that use."""
        return next(self.uses(expression, at), (expression, at))

    def uses(self, expression: str, at: int) -> Iterator[tuple[str, int]]:
        """An expression in a macro with the arguments of each use of the macro, and the place of that use."""
        k = bisect_left(self.macros, at, key=lambda macro: macro[0]) - 1
        if not self.macro_parameters(at):
            yield expression, at
            return
        start, name, names, body = self.macros[k]
        for use in re.compile(rf"\b{name}\(").finditer(self.blank, start + body[1]):
            values, _ = self.arguments(names or [], self.blank, use.end() - 1)
            yield from self.uses(re.sub(r"\b\w+", lambda w, values=values: values.get(w[0], w[0]), expression), use.start())

    def macro_parameters(self, at: int) -> list[str]:
        k = bisect_left(self.macros, at, key=lambda macro: macro[0]) - 1
        return self.macros[k][2] or [] if k >= 0 and at < self.macros[k][0] + self.macros[k][3][1] else []

    def parameters(self, at: int) -> list[str]:
        """The parameters of the macro, or of the `static` routine that asmopt.py inlines, around an offset."""
        return self.macro_parameters(at) or next((names for start, end, names in self.inlined if start < at < end), [])

    def simple(self, expression: str, at: int) -> str:
        """The type of an expression at an offset, the one behind a `typedef` of a number."""
        kind = self.of(expression, at) or ""
        return self.structs.get(kind, {}).get("", kind)

    def register(self, selector: str, at: int) -> str | None:
        """AL or AX for the selector of a `switch` at an offset."""
        return WIDTHS.get(self.simple(selector, at))

    def signed(self, selector: str, at: int) -> bool:
        return self.simple(selector, at) in ("int", "int16_t", "int8_t")


EDITIONS = {"ENGLISH", "HD"}


DEFINED = re.compile(r"(!?)defined\((\w+)\)")
ALL_DEFINED = re.compile(r"#if (?:!?defined\(\w+\)(?: && (?!$)|$))+")


def edition(text: str, defines: tuple[str, ...]) -> str:
    """text for one edition: the `#ifdef`s of EDITIONS decided, the lines left out made empty."""
    lines = text.split("\n")
    nest: list[bool | None] = []  # per open conditional whether its lines stay, None when it is not about an edition
    for i, line in enumerate(lines):
        directive = re.match(r"#\s*(ifdef|ifndef|if|else|endif)\b\s*(\w*)", line)
        about = False
        if directive and directive[1].startswith("if"):
            terms = [("!" * (directive[1] == "ifndef"), directive[2])] if directive[1] != "if" else DEFINED.findall(line)
            holds = [(name in defines) != bool(no) for no, name in terms if name in EDITIONS]
            about = (directive[1] != "if" or ALL_DEFINED.fullmatch(line) is not None) and bool(terms) and (not all(holds) or len(holds) == len(terms))
            nest.append(all(holds) if about else None)
        elif directive and directive[1] == "else":
            about = bool(nest) and nest[-1] is not None
            if nest:
                nest[-1] = not nest[-1] if about else None
        elif directive:
            about = bool(nest) and nest.pop() is not None
        if about or False in nest:
            lines[i] = ""
    return "\n".join(lines)


def _has_arm_break(body: str) -> bool:
    """Whether `body` contains a `break;` not nested inside a `for`/`while`/`do`/`switch` statement."""
    pos, n = 0, len(body)
    token = re.compile(r"\b(?:for|while|do|switch|break)\b")
    while m := token.search(body, pos):
        kw = m[0]
        if kw == "break":
            if re.match(r"\s*;", body[m.end():]):
                return True
            pos = m.end()
            continue
        p = m.end()
        if kw in ("for", "while", "switch"):
            lp = re.match(r"[\s\\]*\(", body[p:])
            if lp is None:
                pos = p
                continue
            p = closing(body, p + lp.end() - 1) + 1
        while p < n and body[p] in " \t\n\\":
            p += 1
        if p < n and body[p] == "{":
            p = closing(body, p) + 1
            if kw == "do":
                semi = body.find(";", p)
                p = semi + 1 if semi >= 0 else n
        else:
            semi = body.find(";", p)
            p = semi + 1 if semi >= 0 else n
        pos = p
    return False


def _unconditional_break(body: str) -> re.Match[str] | None:
    """Match a trailing unconditional `break;` in `body`, rejecting `if (...) break;` / `else break;`."""
    m = re.search(r"\b(break;[\s\\]*)$", body)
    if m is None:
        return None
    before = body[:m.start(1)].rstrip(" \t\n\\")
    if not before or before[-1] in ";{}":
        return m
    if re.search(r"\b(?:else|do)\s*$", before):
        return None
    if before[-1] == ")":
        depth = 0
        k = len(before) - 1
        while k >= 0:
            depth += (before[k] == ")") - (before[k] == "(")
            if depth == 0:
                break
            k -= 1
        if k >= 0 and re.search(r"\b(?:if|while|for)\s*$", before[:k]):
            return None
        return m
    return None


def arms(blank: str, text: str) -> list[tuple[list[str] | None, str]] | None:
    """The arms of a `switch` body as (labels, statements), None for the default's labels; None if they are not Pascal's."""
    seen = outer(blank)
    found: list[tuple[list[str] | None, str]] = []
    at = 0
    while blank[at:].strip(" \t\n\\"):
        labels: list[str] = []
        default = False
        while m := LABEL.match(seen, at):
            default |= bool(m[2])
            if m[1] is not None:
                labels.append(joined(text[m.start(1):m.end(1)]))
            at = m.end()
        following = re.compile(r"[;{}:\\\n][\s\\]*(?:case\b|default[\s\\]*:)").search(seen, max(at - 1, 0))
        end = following.start() + 1 if following else len(text)
        body = blank[at:end]
        leave = _unconditional_break(body)
        last = re.search(r"(?:^|[;{}])[\s\\]*(?:return\b[^;]*|goto\s+\w+);[\s\\]*$", body)
        prefix = body[:leave.start(1)] if leave else body
        if not labels and not default or labels and default or found and found[-1][0] is None or not (leave or last or not following) \
                or _has_arm_break(prefix) or re.search(r"\bcontinue;", body):
            return None
        found.append((None if default else labels, text[at:at + leave.start(1)] if leave else text[at:end]))
        at = end
    return found


def compared(label: str, register: str, signed: bool) -> str:
    """The test of a selector in a register against a label."""
    def wrap(x: str) -> str:
        return f"({x})" if re.search(r"[|^&?,]", outer(masked(x))) else x
    first, dots, last = label.partition(" ... ")
    if not dots:
        return f"{register} == {wrap(label)}"
    value = f"({'int' if register == '_AX' else 'int8_t'}){register}" if signed else register
    return f"{value} >= {wrap(first)} && {value} <= {wrap(last)}"


def spell_cases(text: str) -> str:
    """text with every `switch` Pascal could have written as `case` as Borland must see it, on the same lines."""
    blank = masked(text)
    types = Types(text)
    for m in reversed(list(SWITCH.finditer(blank))):
        end = closing(blank, m.end() - 1)
        body = re.compile(r"[\s\\]*\{").match(blank, end + 1)
        if body is None:
            continue
        close = closing(blank, body.end() - 1)
        found = arms(blank[body.end():close], text[body.end():close])
        if not found or found[0][0] is None:
            continue
        names = [x for labels, _ in found for x in labels or []]
        ranges = any(" ... " in x for x in names)
        values = [constant(end, types.values) for x in names for end in x.split(" ... ")]
        lone = len(values) == 1 and (values[0] == 0 or not found[0][1].strip(" \t\n\\"))  # its test is Borland's own
        if not ranges and (lone or uses_table(values)):
            continue
        selector = joined(text[m.end():end])
        register = types.register(selector, m.start())
        if register is None:
            raise ValueError(f"switch ({selector}): no declaration gives its width; cast it")
        new = f"{{ {register} = {selector};" + "".join(re.findall(r"\\?\n", text[m.start():body.end()]))
        for k, (labels, statements) in enumerate(found):
            tests = [compared(x, register, types.signed(selector, m.start())) for x in labels or []]
            if len(tests) > 1:
                tests = [f"({x})" if "&&" in x else x for x in tests]
            test = "" if labels is None else "if (" + " || ".join(tests) + ") "
            new += ("else " if k else "") + test + "{" + statements + "} "
        lost = text[m.start():close + 1].count("\n") - new.count("\n")
        start = text.rfind("\n", 0, m.start())
        macro = text[start - 1:start] == "\\" or text.startswith("#define", start + 1)
        new += ("\\\n" if macro else "\n") * lost + "}"
        text, blank = text[:m.start()] + new + text[close + 1:], blank[:m.start()] + masked(new) + blank[close + 1:]
    return text
