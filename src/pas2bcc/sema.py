"""Symbol resolution and Delphi 1 ({$A+}) type layout for parsed Pascal units.

Fields >=2 bytes align to even offsets; records containing one round size to even. Undeclared VCL/WinTypes
names become `external` types resolved lazily via `oracle.py`.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from pas2bcc.pascal import Header, Routine, Unit, parse


@dataclass(eq=False)
class Type:
    kind: str  # int, bool, char, enum, real, pointer, record, class, array, string, set, proc, external, untyped, file
    size: int
    signed: bool = False
    target: Type | None = None  # pointer target, array element
    fields: dict[str, tuple[int, Type]] = field(default_factory=dict)  # record / class fields, lowercased
    name: str = ""
    lo: int = 0  # array low bound, enum/subrange low
    hi: int = 0
    parent: Type | None = None  # class parent
    methods: dict[str, tuple[Header, str]] = field(default_factory=dict)  # lowercased -> (header, owning class)
    properties: dict[str, tuple] = field(default_factory=dict)
    is_object: bool = False  # `object` (static) rather than `class` (always a pointer)
    of_object: bool = False  # method pointer
    header: Header | None = None  # procedural type
    members: list = field(default_factory=list)  # unresolved class member decls
    vmt_offset: int | None = None  # byte offset of near VMT word in a static `object`
    vmt_slots: dict[str, int] = field(default_factory=dict)  # lowercased virtual method -> VMT byte offset

    def __repr__(self) -> str:
        return f"Type({self.kind}{':' + self.name if self.name else ''}, {self.size})"


def builtin(kind: str, size: int, signed: bool = False, name: str = "") -> Type:
    return Type(kind, size, signed, name=name)


INTEGER = builtin("int", 2, True, "Integer")
WORD = builtin("int", 2, False, "Word")
BYTE = builtin("int", 1, False, "Byte")
SHORTINT = builtin("int", 1, True, "ShortInt")
LONGINT = builtin("int", 4, True, "LongInt")
BOOLEAN = builtin("bool", 1, name="Boolean")
CHAR = builtin("char", 1, name="Char")
POINTER = Type("pointer", 4, name="Pointer")
STRING = Type("string", 256, hi=255, name="string")
UNTYPED = Type("untyped", 0)
BUILTINS = {
    "integer": INTEGER, "word": WORD, "byte": BYTE, "shortint": SHORTINT, "longint": LONGINT,
    "cardinal": WORD, "smallint": INTEGER, "boolean": BOOLEAN, "bytebool": BOOLEAN, "wordbool": builtin("bool", 2, name="WordBool"),
    "longbool": builtin("bool", 4, name="LongBool"), "char": CHAR, "pointer": POINTER,
    "pchar": Type("pointer", 4, target=CHAR, name="PChar"), "string": STRING,
    "real": builtin("real", 6, name="Real"), "single": builtin("real", 4, name="Single"),
    "double": builtin("real", 8, name="Double"), "extended": builtin("real", 10, name="Extended"),
    "comp": builtin("real", 8, name="Comp"), "tdatetime": builtin("real", 8, name="TDateTime"),
    "text": Type("file", 256, name="Text"), "textfile": Type("file", 256, name="Text"),
    "shortstring": STRING, "ansistring": STRING,
    "pstring": Type("pointer", 4, target=STRING, name="PString"),
    # WinTypes/Win32 handles and VCL scalars the tree uses without declaring
    "dword": builtin("int", 4, False, "DWORD"), "longword": builtin("int", 4, False, "LongWord"),
    "tcolorref": builtin("int", 4, False, "TColorRef"), "hresult": LONGINT,
    "thandle": WORD, "hwnd": WORD, "hdc": WORD, "hbitmap": WORD, "hpalette": WORD, "hbrush": WORD,
    "hpen": WORD, "hfont": WORD, "hrgn": WORD, "hmenu": WORD, "hicon": WORD, "hcursor": WORD,
    "hinstance": WORD, "hglobal": WORD, "hmetafile": WORD, "bool": WORD, "uint": WORD,
    "tcolor": builtin("int", 4, True, "TColor"), "tmodalresult": WORD,
    "tshiftstate": Type("set", 1, name="TShiftState"), "tcloseaction": Type("enum", 1, name="TCloseAction"),
    "tmousebutton": Type("enum", 1, name="TMouseButton"),
    "tpoint": Type("record", 4, name="TPoint", fields={"x": (0, INTEGER), "y": (2, INTEGER)}),
    "trect": Type("record", 8, name="TRect", fields={"left": (0, INTEGER), "top": (2, INTEGER),
                                                  "right": (4, INTEGER), "bottom": (6, INTEGER)}),
    "tmethod": Type("record", 8, name="TMethod", fields={"code": (0, POINTER), "data": (4, POINTER)}),
    "tsearchrec": Type("record", 44, name="TSearchRec", fields={
        "fill": (0, Type("array", 21, target=BYTE, lo=0, hi=20)),
        "attr": (21, BYTE),
        "time": (22, LONGINT),
        "size": (26, LONGINT),
        "name": (30, Type("string", 13, hi=12)),
    }),
    # Standard VCL class types (used in typecasts and class-method calls when VCL units aren't parsed)
    **{n.lower(): Type("external", 4, name=n) for n in (
        "TObject", "TPersistent", "TComponent", "TControl", "TWinControl", "TForm",
        "TImage", "TTimer", "TMediaPlayer", "TBitmap", "TCanvas", "TPicture",
        "TPanel", "TEdit", "TButton", "TLabel", "TSpeedButton", "TList",
        "TStrings", "TStringList", "TStream", "TFileStream", "TMemoryStream",
        "TThread", "TApplication", "TScreen", "Exception",
    )},
}
BUILTINS["ppoint"] = Type("pointer", 4, target=BUILTINS["tpoint"], name="PPoint")
BUILTIN_CONSTS: dict[str, tuple[int, Type]] = {
    "mbleft": (0, BUILTINS["tmousebutton"]),
    "mbright": (1, BUILTINS["tmousebutton"]),
    "mbmiddle": (2, BUILTINS["tmousebutton"]),
    "ssshift": (0, BYTE), "ssalt": (1, BYTE), "ssctrl": (2, BYTE),
    "ssleft": (3, BYTE), "ssright": (4, BYTE), "ssmiddle": (5, BYTE), "ssdouble": (6, BYTE),
    "canone": (0, BUILTINS["tcloseaction"]), "cahide": (1, BUILTINS["tcloseaction"]),
    "cafree": (2, BUILTINS["tcloseaction"]), "caminimize": (3, BUILTINS["tcloseaction"]),
    "mrnone": (0, WORD), "mrok": (1, WORD), "mrcancel": (2, WORD), "mrabort": (3, WORD),
    "mrretry": (4, WORD), "mrignore": (5, WORD), "mryes": (6, WORD), "mrno": (7, WORD), "mrall": (8, WORD),
    # Win16/Win32 virtual key codes, raster ops, and VCL constants (win16.h / vcl.h)
    "vk_back": (8, WORD), "vk_tab": (9, WORD), "vk_return": (13, WORD), "vk_shift": (16, WORD),
    "vk_control": (17, WORD), "vk_menu": (18, WORD), "vk_pause": (19, WORD), "vk_escape": (27, WORD),
    "vk_space": (32, WORD), "vk_prior": (33, WORD), "vk_next": (34, WORD), "vk_end": (35, WORD),
    "vk_home": (36, WORD), "vk_left": (37, WORD), "vk_up": (38, WORD), "vk_right": (39, WORD),
    "vk_down": (40, WORD), "vk_insert": (45, WORD), "vk_delete": (46, WORD),
    "vk_numpad0": (96, WORD), "vk_numpad1": (97, WORD), "vk_numpad2": (98, WORD), "vk_numpad3": (99, WORD),
    "vk_numpad4": (100, WORD), "vk_numpad5": (101, WORD), "vk_numpad6": (102, WORD), "vk_numpad7": (103, WORD),
    "vk_numpad8": (104, WORD), "vk_numpad9": (105, WORD), "vk_add": (107, WORD), "vk_subtract": (109, WORD),
    "vk_decimal": (110, WORD),
    **{f"vk_f{k}": (111 + k, WORD) for k in range(1, 13)},
    "srccopy": (0x00CC0020, LONGINT), "srcand": (0x008800C6, LONGINT),
    "srcinvert": (0x00660046, LONGINT), "srcpaint": (0x00EE0086, LONGINT), "blackness": (0x00000042, LONGINT),
    "mb_ok": (0, WORD), "coloroncolor": (3, INTEGER),
    "crdefault": (0, INTEGER), "crhourglass": (-11, INTEGER), "crnodrop": (-12, INTEGER), "wsnormal": (0, BYTE),
    "mtwarning": (0, BYTE), "mterror": (1, BYTE), "mtinformation": (2, BYTE), "mtconfirmation": (3, BYTE),
    "mbyes": (0, BYTE), "mbno": (1, BYTE), "mbok": (2, BYTE), "mbcancel": (3, BYTE),
    "mpstopped": (1, BYTE), "invalid_socket": (-1, LONGINT),
    "maxint": (32767, INTEGER), "maxlongint": (2147483647, LONGINT),
    "faanyfile": (0x3F, WORD), "fadirectory": (0x10, WORD), "fahidden": (0x02, WORD),
    "fareadonly": (0x01, WORD), "fasysfile": (0x04, WORD), "faarchive": (0x20, WORD),
}
EXTERNAL_CLASS_SIZE = 4  # a class variable is a far pointer
# Delphi 1 VCL instance sizes (verified via DCC oracle); oracle/external_sizes override when present
VCL_INSTANCE_SIZES: dict[str, int] = {
    "tobject": 4,
    "tpersistent": 4,
    "tstrings": 6,
    "tlist": 12,
    "exception": 12,
    "tcomponent": 26,
    "tstringlist": 28,
    "ttimer": 40,
    "tcontrol": 138,
    "timage": 150,
    "twincontrol": 216,
    "tedit": 236,
    "tform": 380,
}


def align(offset: int, t: Type) -> int:
    return offset + (offset & 1) if t.size >= 2 or t.kind in ("record", "array") and t.size >= 2 else offset


@dataclass
class Symbol:
    kind: str  # const, type, var, routine, param, local, field, unit
    name: str
    unit: str
    type: Type | None = None
    value: object = None  # const expression, routine (Routine or Header)
    mode: str = ""  # param mode
    absolute: object = None


class Program:
    """Every reachable Pascal unit in `directory` parsed for one edition, with global symbols per unit."""

    def __init__(
        self,
        directory: Path,
        defines: frozenset[str] = frozenset(),
        oracle=None,
        entry_dpr: str | Path | None = None,
        external_sizes: dict[str, int] | None = None,
    ) -> None:
        """Load units from `directory` (`oracle`/`external_sizes` resolve external parent sizes; `entry_dpr` defaults to unique `*.DPR`, `HOLIDAY.DPR`, or all `*.PAS`)."""
        self.oracle = oracle
        self.external_sizes = {k.lower(): v for k, v in (external_sizes or {}).items()}
        self.units: dict[str, Unit] = {}
        self.pending: list = []  # (pointer type, unit, target node, scope): resolved after a section
        self.classes: list = []  # (class type, unit, scope): laid out after all units are declared
        self.laid: set[int] = set()  # ids of the classes laid out; self.classes keeps them alive
        self.laid_classes = 0  # leading entries of self.classes laid out
        files = {path.stem.lower(): path for path in directory.glob("*.PAS")}
        dpr: Path | None = None
        if entry_dpr is not None:
            candidate = Path(entry_dpr)
            candidate = candidate if candidate.is_absolute() else directory / candidate
            if candidate.is_file():
                dpr = candidate
        else:
            dprs = sorted(directory.glob("*.DPR"))
            if len(dprs) == 1:
                dpr = dprs[0]
            elif (directory / "HOLIDAY.DPR").is_file():
                dpr = directory / "HOLIDAY.DPR"
        if dpr is not None:
            todo = [u.lower() for u in parse(dpr.read_bytes().decode("latin-1"), defines, directory).uses]
        else:  # a test directory: every unit
            todo = list(files)
        while todo:
            name = todo.pop()
            if name in self.units or name not in files:
                continue
            unit = parse(files[name].read_bytes().decode("latin-1"), defines, directory)
            self.units[name] = unit
            todo += [u.lower() for u in unit.uses]
        self.units = dict(sorted(self.units.items()))
        self.scopes: dict[str, dict[str, Symbol]] = {}  # unit -> its interface and implementation names
        self.public: dict[str, dict[str, Symbol]] = {}  # unit -> its interface names
        self._visible_public: dict[str, dict[str, Symbol]] = {}
        self.types_done: dict[int, Type] = {}
        self.externals: dict[str, Type] = {}
        for name in self.units:
            self.public[name], self.scopes[name] = {}, {}
        for name in self.uses_order():
            self.declare(name, self.units[name].interface, self.public[name], self.scopes[name])
        for name, unit in self.units.items():
            merged: dict[str, Symbol] = {}
            for used in unit.uses:
                merged.update(self.public.get(used.lower(), {}))
            self._visible_public[name] = merged
        for name, unit in self.units.items():
            self.declare(name, unit.implementation, None, self.scopes[name])
        if oracle is not None:
            oracle.ask([("instance", t.parent.name) for t, _, _ in self.classes
                        if t.parent is not None and t.parent.kind == "external"])
        self.resolve_pending()

    def uses_order(self) -> list[str]:
        """Units with each after the units its interface uses (interface uses cannot be circular)."""
        order: list[str] = []
        def visit(name: str) -> None:
            if name in order or name not in self.units:
                return
            order.append(name)  # placeholder against cycles through implementation uses
            order.remove(name)
            for used in self.units[name].interface_uses:
                visit(used.lower())
            if name not in order:
                order.append(name)
        for name in self.units:
            visit(name)
        return order

    # ---- declarations
    def declare(self, unit: str, decls: list, public: dict | None, scope: dict, local: bool = False) -> None:
        for d in decls:
            entries: list[Symbol] = []
            if isinstance(d, (Routine, Header)):
                header = d.header if isinstance(d, Routine) else d
                if "." in header.name:
                    continue  # a method body: reached through its class
                key = header.name.lower()
                if key in scope and isinstance(d, Routine):
                    prev = scope[key].value
                    if isinstance(prev, Header) and len(prev.params) == len(d.header.params):
                        for old_p, new_p in zip(prev.params, d.header.params):
                            if new_p.default is None and old_p.default is not None:
                                new_p.default = old_p.default
                    scope[key].value = d  # the body of an interface or forward header
                    continue
                entries.append(Symbol("routine", header.name, unit, value=d))
            elif d[0] == "const":
                entries.append(Symbol("const" if d[2] is None else "var", d[1], unit,
                                      type=self.type_of(unit, d[2], scope) if d[2] is not None else None, value=d[3]))
            elif d[0] == "type":
                existing = scope.get(d[1].lower())
                if isinstance(d[2], tuple) and d[2][0] == "class" and existing is not None \
                        and existing.kind == "type" and existing.type is not None \
                        and existing.type.kind == "class" and not existing.type.members and existing.type.parent is None:
                    # Complete a forward class declaration in place so earlier references see its fields/methods.
                    t = existing.type
                    t.size = 0 if d[2][3] == "object" else 4
                    t.is_object = d[2][3] == "object"
                    t.parent = self.named(unit, d[2][1], scope) if d[2][1] else None
                    t.members = d[2][2]
                    self.classes.append((t, unit, scope))
                else:
                    t = self.type_of(unit, d[2], scope, d[1])
                entries.append(Symbol("type", d[1], unit, type=t))
                if t.kind == "enum" and isinstance(d[2], tuple) and d[2][0] == "enum":
                    for i, member in enumerate(d[2][1]):
                        entries.append(Symbol("const", member, unit, type=t, value=("num", i)))
            elif d[0] == "var":
                t = self.type_of(unit, d[2], scope)
                for n in d[1]:
                    entries.append(Symbol("var", n, unit, type=t, absolute=d[3], value=d[4]))
            for s in entries:
                scope[s.name.lower()] = s
                if public is not None:
                    public[s.name.lower()] = s

    def type_of(self, unit: str, node: Any, scope: dict, name: str = "") -> Type:
        try:
            return self.build_type(unit, node, scope, name)
        except ValueError as e:  # an external constant in a bound: unknown until the oracle reads it
            return Type("unknown", 0, name=name or str(e))

    def build_type(self, unit: str, node: Any, scope: dict, name: str = "") -> Type:
        kind = node[0]
        if kind == "name":
            return self.named(unit, node[1], scope)
        if kind == "pointer":
            target = node[1]
            t = Type("pointer", 4, name=name)
            self.pending.append((t, unit, target, scope))  # targets may be declared later in the section
            return t
        if kind == "array":
            elem = self.type_of(unit, node[2], scope)
            t = elem
            for dim in reversed(node[1]):
                lo, hi = self.bounds(unit, dim, scope)
                t = Type("array", (hi - lo + 1) * t.size, target=t, lo=lo, hi=hi)
            t.name = name
            return t
        if kind == "record":
            t = Type("record", 0, name=name)
            t.size = self.layout(unit, node[1], scope, t.fields, 0, packed=node[2])
            return t
        if kind == "class":
            t = Type("class", 0 if node[3] == "object" else 4, name=name, is_object=node[3] == "object")
            t.parent = self.named(unit, node[1], scope) if node[1] else None
            t.members = node[2]
            self.classes.append((t, unit, scope))
            return t
        if kind == "forward_class":
            return Type("class", 4, name=name)
        if kind == "classref":
            return Type("classref", 4, name=name)
        if kind == "set":
            lo, hi = self.bounds(unit, node[1], scope)
            return Type("set", (hi // 8) - (lo // 8) + 1, name=name, lo=lo, hi=hi)
        if kind == "string":
            n = self.const_int(unit, node[1], scope)
            return Type("string", n + 1, hi=n, name=name)
        if kind == "enum":
            return Type("enum", 1 if len(node[1]) <= 256 else 2, name=name, hi=len(node[1]) - 1)
        if kind == "range":
            lo, hi = self.const_int(unit, node[1], scope), self.const_int(unit, node[2], scope)
            size = 1 if -128 <= lo and hi <= 255 else 2 if -32768 <= lo and hi <= 65535 else 4
            return Type("int", size, signed=lo < 0, name=name, lo=lo, hi=hi)
        if kind == "proc":
            return Type("proc", 8 if node[2] else 4, name=name, header=node[1], of_object=node[2])
        if kind == "file":
            return Type("file", 128, name=name)
        if kind == "open":
            return Type("array", 0, target=self.type_of(unit, node[1], scope), name=name)
        raise ValueError(f"type node {kind}")

    def resolve_pending(self) -> None:
        while self.pending:
            t, unit, target, scope = self.pending.pop()
            t.target = self.type_of(unit, target, scope)
        owners = {id(c): (u, s) for c, u, s in self.classes}
        def lay(t: Type, unit: str, scope: dict) -> None:
            if id(t) in self.laid:
                return
            self.laid.add(id(t))
            base = 0
            if t.parent is not None:
                if t.parent.kind == "class" and id(t.parent) in owners:
                    lay(t.parent, *owners[id(t.parent)])
                    base = t.parent.lo  # instance size kept in lo
                    t.fields.update(t.parent.fields)
                    t.methods.update(t.parent.methods)
                    t.properties.update(t.parent.properties)
                    if t.is_object:
                        t.vmt_offset = t.parent.vmt_offset
                        t.vmt_slots = dict(t.parent.vmt_slots)
                else:  # an external (VCL) parent: oracle, explicit override, or built-in Delphi 1 VCL size
                    size = self.oracle.get(("instance", t.parent.name)) if self.oracle is not None else None
                    if not isinstance(size, int):
                        key = t.parent.name.lower()
                        size = self.external_sizes.get(key, VCL_INSTANCE_SIZES.get(key))
                    base = size if isinstance(size, int) else -1
            elif not t.is_object:
                base = 4  # TObject: the VMT pointer
            fields = [m for m in t.members if isinstance(m, tuple) and m[0] == "field"]
            if base >= 0:
                t.lo = self.layout(unit, [(m[1], m[2]) for m in fields], scope, t.fields, base, packed=t.is_object)
            else:
                t.lo = -1
                t.fields.update({n.lower(): (None, self.type_of(unit, m[2], scope)) for m in fields for n in m[1]})
            owner = t.name
            has_vmt_trigger = False
            next_slot = (max(t.vmt_slots.values()) + 4) if t.vmt_slots else 0x08
            for m in t.members:
                if isinstance(m, Header):
                    mkey = m.name.lower()
                    t.methods[mkey] = (m, owner)
                    is_virt = any(d in ("virtual", "dynamic", "override") for d in m.directives)
                    if t.is_object and (is_virt or m.kind == "constructor"):
                        has_vmt_trigger = True
                    if t.is_object and is_virt and mkey not in t.vmt_slots:
                        t.vmt_slots[mkey] = next_slot
                        next_slot += 4
                elif m[0] == "property":
                    t.properties[m[1].lower()] = (m[2], m[3], owner)
            if t.is_object:
                if t.vmt_offset is None and has_vmt_trigger:
                    t.vmt_offset = t.lo
                    t.lo += 2
                t.size = t.lo
        for t, unit, scope in self.classes[self.laid_classes:]:
            lay(t, unit, scope)
        self.laid_classes = len(self.classes)
        while self.pending:
            t, unit, target, scope = self.pending.pop()
            t.target = self.type_of(unit, target, scope)

    def layout(self, unit: str, field_list: list, scope: dict, out: dict, offset: int, packed: bool = False) -> int:
        """Lay field_list out from offset into out; the end offset. A packed record has no alignment."""
        place = (lambda o, t: o) if packed else align
        widest = 0
        for entry in field_list:
            if entry[0] == "variant":
                _, tag, tag_type, arms = entry
                if tag:
                    t = self.type_of(unit, tag_type, scope)
                    offset = place(offset, t)
                    out[tag.lower()] = (offset, t)
                    offset += t.size
                start, end = offset, offset
                for arm in arms:
                    end = max(end, self.layout(unit, arm, scope, out, start, packed))
                offset = end
                continue
            names, node = entry
            t = self.type_of(unit, node, scope)
            for n in names:
                offset = place(offset, t)
                out[n.lower()] = (offset, t)
                offset += t.size
                widest = max(widest, t.size)
        return offset + (offset & 1) if widest >= 2 and not packed else offset

    def bounds(self, unit: str, node: Any, scope: dict) -> tuple[int, int]:
        if node[0] == "range":
            return self.const_int(unit, node[1], scope), self.const_int(unit, node[2], scope)
        t = self.type_of(unit, node, scope)
        if t.kind == "enum" or t.kind == "int" and t.hi:
            return t.lo, t.hi
        if t.kind in ("bool", "char") or t.kind == "int" and t.size == 1:
            return (0, 1) if t.kind == "bool" else (-128, 127) if t.signed else (0, 255)
        raise ValueError(f"no bounds for {node}")

    def named(self, unit: str, dotted: str, scope: dict) -> Type:
        key = dotted.lower().rpartition(".")[2]
        if "." in dotted and dotted.lower().partition(".")[0] in self.public:
            s = self.public[dotted.lower().partition(".")[0]].get(key)
        else:
            s = scope.get(key) or self.find_public(unit, key)
        if s is not None and s.kind == "type" and s.type is not None:
            return s.type
        if key in BUILTINS:
            return BUILTINS[key]
        if key not in self.externals:
            self.externals[key] = Type("external", EXTERNAL_CLASS_SIZE, name=dotted.rpartition(".")[2])
        return self.externals[key]

    def find_public(self, unit: str, key: str) -> Symbol | None:
        vis = self._visible_public.get(unit)
        if vis is not None:
            return vis.get(key)
        for name in reversed(self.units[unit].uses):
            s = self.public.get(name.lower(), {}).get(key)
            if s is not None:
                return s
        return None

    def const_int(self, unit: str, node: Any, scope: dict) -> int:
        v = self.fold(unit, node, scope)
        if not isinstance(v, int):
            raise ValueError(f"not an integer constant: {node}")
        return v

    def fold(self, unit: str, node: Any, scope: dict) -> Any:
        """A constant expression's value (int or str), or None."""
        kind = node[0]
        if kind == "num":
            return node[1]
        if kind == "str":
            return ord(node[1]) if len(node[1]) == 1 else node[1]
        if kind == "field" and node[1][0] == "name" and node[1][1].lower() in self.public:
            s = self.public[node[1][1].lower()].get(node[2].lower())
            return self.fold(s.unit, s.value, self.scopes[s.unit]) if s is not None and s.kind == "const" else None
        if kind == "name":
            key = node[1].lower()
            s = scope.get(key) or self.find_public(unit, key)
            if s is not None and s.kind == "const":
                return self.fold(s.unit, s.value, self.scopes[s.unit])
            if key in BUILTIN_CONSTS:
                return BUILTIN_CONSTS[key][0]
            return {"true": 1, "false": 0, "maxint": 32767, "maxlongint": 2147483647}.get(key)
        if kind == "un":
            v = self.fold(unit, node[2], scope)
            if v is None:
                return None
            if node[1] == "-" and isinstance(v, (int, float)):
                return -v
            return ~v if isinstance(v, int) else None
        if kind == "bin":
            a, b = self.fold(unit, node[2], scope), self.fold(unit, node[3], scope)
            if isinstance(a, (int, float)) and isinstance(b, (int, float)) and (isinstance(a, float) or isinstance(b, float) or node[1] == "/"):
                if node[1] == "/":
                    return (a / b) if b else None
                fops = {"+": a + b, "-": a - b, "*": a * b}
                return fops.get(node[1])
            if not isinstance(a, int) or not isinstance(b, int):
                return None
            ops = {"+": a + b, "-": a - b, "*": a * b, "div": int(a / b) if b else None, "mod": a % b if b else None,
                   "and": a & b, "or": a | b, "xor": a ^ b, "shl": a << b, "shr": a >> b}
            return ops.get(node[1])
        if kind == "call" and node[1][0] == "name":
            fn = node[1][1].lower()
            if fn in ("ord", "chr", "byte", "word", "integer", "longint") and len(node[2]) == 1:
                return self.fold(unit, node[2][0], scope)
            if fn == "sizeof" and len(node[2]) == 1:
                arg = node[2][0]
                if arg[0] == "name":
                    key = arg[1].lower()
                    s = scope.get(key) or self.find_public(unit, key)
                    if s is not None and s.type is not None and s.type.size > 0:
                        return s.type.size
                    return self.named(unit, arg[1], scope).size
                if arg[0] == "field" and arg[1][0] == "name" and arg[1][1].lower() in self.public:
                    s = self.public[arg[1][1].lower()].get(arg[2].lower())
                    if s is not None and s.type is not None and s.type.size > 0:
                        return s.type.size
            if fn in ("low", "high") and len(node[2]) == 1:
                arg = node[2][0]
                t = None
                if arg[0] == "name":
                    key = arg[1].lower()
                    s = scope.get(key) or self.find_public(unit, key)
                    t = s.type if s is not None and s.type is not None else BUILTINS.get(key)
                elif arg[0] == "field" and arg[1][0] == "name" and arg[1][1].lower() in self.public:
                    s = self.public[arg[1][1].lower()].get(arg[2].lower())
                    t = s.type if s is not None else None
                if t is not None:
                    b = type_bounds(t)
                    if b is not None:
                        return b[0] if fn == "low" else b[1]
        return None


def type_bounds(t: Type) -> tuple[int, int] | None:
    """Return `(lo, hi)` for ordinal, fixed array, or string types, or `None` when unbounded."""
    if t.kind == "enum":
        return t.lo, t.hi
    if t.kind == "bool":
        return 0, 1
    if t.kind == "char":
        return 0, 255
    if t.kind == "int":
        if t.hi != 0 or t.lo != 0:
            return t.lo, t.hi
        return {
            (1, False): (0, 255), (1, True): (-128, 127),
            (2, False): (0, 65535), (2, True): (-32768, 32767),
            (4, False): (0, 0xFFFFFFFF), (4, True): (-2147483648, 2147483647),
        }.get((t.size, t.signed))
    if t.kind == "array" and t.size > 0:
        return t.lo, t.hi
    if t.kind == "string":
        return 0, t.hi
    return None


def routine_scope(program: Program, unit: str, routine: Routine) -> dict[str, Symbol]:
    """The names visible inside routine: the unit scope plus params, locals and (for a method) Self."""
    scope = dict(program.scopes[unit])
    header = routine.header
    if "." in header.name:
        cls_name = header.name.rpartition(".")[0]
        cls = program.named(unit, cls_name, scope)
        scope["self"] = Symbol("param", "Self", unit, type=cls)
    for p in header.params:
        t = program.type_of(unit, p.type, scope) if p.type is not None else UNTYPED
        for n in p.names:
            scope[n.lower()] = Symbol("param", n, unit, type=t, mode=p.mode)
    if header.result is not None:
        scope["result"] = Symbol("local", "Result", unit, type=program.type_of(unit, header.result, scope))
    program.declare(unit, routine.decls, None, scope)
    program.resolve_pending()
    return scope
