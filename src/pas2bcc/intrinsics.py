"""Pascal built-in routine, RTL, and Win16/Win32 API intrinsic lowerings for `Translator`."""

from __future__ import annotations

from typing import TYPE_CHECKING

from pas2bcc.sema import (
    BOOLEAN,
    BUILTINS,
    BYTE,
    CHAR,
    INTEGER,
    LONGINT,
    POINTER,
    STRING,
    WORD,
    Type,
    type_bounds,
)

if TYPE_CHECKING:
    from pas2bcc.translate import Translator


class Unsupported(Exception):
    pass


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
        fn = "ReadLnStd" if ln else "ReadStd"
        tr.out.externs[fn] = f"extern void {fn}();"
        return f"{fn}()", Type("void", 0)
    file, ft = tr.expr(args[0], None)
    if ft.kind != "file":
        fn = "ReadLnStd" if ln else "ReadStd"
        tr.out.externs[fn] = f"extern void {fn}();"
        cargs = [tr.expr(a, None)[0] for a in args]
        return f"{fn}({', '.join(cargs)})", Type("void", 0)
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
        saved = tr._snapshot()
        try:
            text, t = tr.expr(args[0], None)
        except Unsupported:
            tr._restore(saved)
            raise
        if t.kind == "array" and t.hi < t.lo:
            if which == 0:
                tr._restore(saved)
                return "0", INTEGER
            if t.size == 0 and args[0][0] == "name":
                return f"{text}_High", INTEGER
            tr.out.externs["DynArrayLength"] = "extern int DynArrayLength(void *Array);"
            return f"(DynArrayLength({text}) - 1)", INTEGER
        tr._restore(saved)
        b = type_bounds(t)
        if b is None:
            raise Unsupported("Low/High of unbounded type")
        v = b[which]
    return (str(v) if -10 < v < 10 else hex(v) if v >= 0 else str(v)), \
        (INTEGER if -32768 <= v <= 32767 else WORD if 0 <= v <= 65535 else LONGINT)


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
    if pt.kind == "external" or (pt.kind == "pointer" and (pt.target is None or pt.target.size <= 0)):
        tr.out.externs["SysFreeMem"] = "extern void SysFreeMem(void *P);"
        return f"SysFreeMem({slot})", Type("void", 0)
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
            anc = obj_t.parent
            while anc is not None and anc.kind == "class":
                anc = anc.parent
            if anc is not None and anc.kind == "external":
                cargs = [tr.expr(v, None)[0] for v in margs]
                fn = f"{anc.name}__{mname}"
                tr.out.externs[fn] = f"extern void {fn}();"
                return f"{fn}({', '.join([*cargs, slot])})", Type("void", 0)
            raise Unsupported(f"object member {mname}")
        header, owner = obj_t.methods[mname.lower()]
        return tr.emit_method_call(slot, obj_t, header, owner, margs, ["(_AX = 1, _AX)"])
    if pt.target.size <= 0:
        raise Unsupported("Dispose target")
    tr.out.externs["FreeMem"] = "extern void FreeMem(TObject P, uint16_t Size);"
    return f"FreeMem(*(TObject *)&{slot}, {hex(pt.target.size)})", Type("void", 0)


def intrinsic_getmem(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 2:
        raise Unsupported("GetMem arguments")
    tr.out.externs["GetMem"] = "extern void *GetMem(uint16_t Size);"
    slot = pointer_slot(tr, args[0])
    size, _ = tr.expr(args[1], WORD)
    return f"*(void **)&{slot} = GetMem({size})", Type("void", 0)


def intrinsic_freemem(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) == 1:
        tr.out.externs["SysFreeMem"] = "extern void SysFreeMem(void *P);"
        slot = pointer_slot(tr, args[0])
        return f"SysFreeMem({slot})", Type("void", 0)
    if len(args) != 2:
        raise Unsupported("FreeMem arguments")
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
        saved = tr._snapshot()
        try:
            _, t = tr.expr(args[0], None)
        finally:
            tr._restore(saved)
        if t.size <= 0:
            raise Unsupported("SizeOf an expression")
        size = t.size
    return hex(size), WORD


def intrinsic_length(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 1:
        raise Unsupported("Length arguments")
    saved = tr._snapshot()
    try:
        text, t = tr.expr(args[0], None)
    except Unsupported:
        tr._restore(saved)
        return f"{tr.string(args[0])}[0]", Type("int", 1)
    if t.kind == "array":
        if t.size == 0 and args[0][0] == "name":
            return f"({text}_High + 1)", INTEGER
        if t.hi < t.lo:
            tr.out.externs["DynArrayLength"] = "extern int DynArrayLength(void *Array);"
            return f"DynArrayLength({text})", INTEGER
        tr._restore(saved)
        return str(t.hi - t.lo + 1), INTEGER
    if t.kind == "string":
        return f"{text}[0]", Type("int", 1)
    tr._restore(saved)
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
    saved = tr._snapshot()
    try:
        arr_text, arr_t = tr.expr(args[0], None)
    except Unsupported:
        tr._restore(saved)
        arr_text, arr_t = "", None
    if arr_t is not None and arr_t.kind == "array":
        idx, _ = tr.expr(args[1], INTEGER)
        cnt, _ = tr.expr(args[2], INTEGER)
        tr.out.externs["DynArrayCopy"] = "extern void *DynArrayCopy(void *Array, int Index, int Count);"
        return f"DynArrayCopy({arr_text}, {idx}, {cnt})", arr_t
    if arr_t is not None and arr_t.kind == "string":
        s = arr_text
    else:
        tr._restore(saved)
        s = tr.string(args[0])
    tr.out.externs["SysCopy"] = "/* STRING RESULT */ extern void SysCopy(uint8_t *Temp, uint8_t *S, int Index, int Count);"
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
    if t.kind == "class" and t.is_object:
        raise Unsupported("Assigned of object")
    if t.kind == "proc" and t.of_object:
        return f"({tr.paren(text)}.Code != 0)", BOOLEAN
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
    if tt.kind != "set" or tt.lo != 0:
        raise Unsupported("Include/Exclude on large set")
    elem, _ = tr.expr(args[1], BYTE)
    if tt.size in (1, 2):
        cast = "uint8_t" if tt.size == 1 else "uint16_t"
        op = "|= " if add else "&= ~"
        return f"({target} {op}({cast})(1 << {tr.paren(elem)}))", Type("void", 0)
    op = "|= " if add else "&= ~"
    p = tr.paren(elem)
    return f"(((uint8_t *)&{target})[{p} >> 3] {op}(uint8_t)(1 << ({p} & 7)))", Type("void", 0)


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


def intrinsic_format(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 2:
        raise Unsupported("Format arguments")
    tr.out.externs["Format"] = "/* STRING RESULT */ extern void Format(uint8_t *Result, uint8_t *Fmt, ...);"
    fmt = tr.string(args[0])
    elems = args[1][1] if isinstance(args[1], tuple) and args[1][0] == "set" else [args[1]]
    vals = [tr.expr(x, None)[0] for x in elems]
    temp = tr.string_temp()
    tr.emit_before(f"Format({', '.join([temp, fmt, *vals])});")
    return temp, STRING


def intrinsic_write(tr: Translator, args: list, ln: bool) -> tuple[str, Type]:
    fn = "WriteLn" if ln else "Write"
    tr.out.externs[fn] = f"extern void {fn}();"
    vals = [tr.expr(a, None)[0] for a in args]
    return f"{fn}({', '.join(vals)})", Type("void", 0)


def intrinsic_strpas(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 1:
        raise Unsupported("StrPas arguments")
    tr.out.externs["StrPas"] = "/* STRING RESULT */ extern void StrPas(uint8_t *Result, char *S);"
    text, _ = tr.expr(args[0], BUILTINS["pchar"])
    temp = tr.string_temp()
    tr.emit_before(f"StrPas({temp}, (char *){tr.paren(text)});")
    return temp, STRING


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
        if ret.kind == "string":
            temp = tr.string_temp()
            tr.emit_before(f"{name}({', '.join([temp, *parts])});")
            return temp, STRING
        return f"{name}({', '.join(parts)})", ret
    return translate


def intrinsic_ext_api(name: str, ret: Type = INTEGER, string_result: bool = False):
    """Lower a standard Win32/RTL/Math/WinSock external API call."""
    def translate(tr: Translator, args: list) -> tuple[str, Type]:
        cargs = [tr.expr(a, None)[0] for a in args]
        if string_result:
            tr.out.externs[name] = f"/* STRING RESULT */ extern void {name}(uint8_t *Result, ...);"
            temp = tr.string_temp()
            tr.emit_before(f"{name}({', '.join([temp, *cargs])});")
            return temp, STRING
        rctype = (
            "void" if ret.kind == "void" else "double" if ret.kind == "real"
            else f"struct {tr.struct(ret)}" if ret.kind == "record"
            else "void *" if ret.kind in ("pointer", "external") else "int32_t"
        )
        tr.out.externs[name] = f"extern {rctype} {name}();"
        return f"{name}({', '.join(cargs)})", ret
    return translate


def intrinsic_get_env(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) == 1:
        tr.out.externs["SysGetEnvironmentVariable"] = "/* STRING RESULT */ extern void SysGetEnvironmentVariable(uint8_t *Result, uint8_t *Name);"
        temp = tr.string_temp()
        tr.emit_before(f"SysGetEnvironmentVariable({temp}, {tr.string(args[0])});")
        return temp, STRING
    cargs = [tr.expr(a, None)[0] for a in args]
    tr.out.externs["GetEnvironmentVariable"] = "extern int32_t GetEnvironmentVariable();"
    return f"GetEnvironmentVariable({', '.join(cargs)})", LONGINT


def intrinsic_typeinfo(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) != 1 or args[0][0] != "name":
        raise Unsupported("TypeInfo arguments")
    sym = f"{args[0][1]}_TypeInfo"
    tr.out.externs[sym] = f"extern uint8_t FAR CDECL {sym}[];"
    return sym, POINTER


def intrinsic_assert(tr: Translator, args: list) -> tuple[str, Type]:
    if len(args) not in (1, 2):
        raise Unsupported("Assert arguments")
    cond, _ = tr.expr(args[0], BOOLEAN)
    if len(args) == 1:
        tr.out.externs["SysAssert"] = "extern void SysAssert(uint8_t Cond);"
        return f"SysAssert({cond})", Type("void", 0)
    msg = tr.string(args[1])
    tr.out.externs["SysAssertMsg"] = "extern void SysAssertMsg(uint8_t Cond, uint8_t *Msg);"
    return f"SysAssertMsg({cond}, {msg})", Type("void", 0)


def intrinsic_str_conv(tr: Translator, args: list) -> tuple[str, Type]:
    cargs = [tr.expr(a, None)[0] for a in args]
    tr.out.externs["SysStr"] = "extern void SysStr();"
    return f"SysStr({', '.join(cargs)})", Type("void", 0)


ZERO_ARG_INTRINSICS = frozenset({
    "ioresult", "randomize", "halt", "date", "gettickcount",
    "abort", "now", "pi", "time", "writeln", "getcurrentprocessid", "getcurrentthreadid",
    "wsagetlasterror", "wsacleanup", "gdiflush", "getforegroundwindow", "couninitialize",
    "getfocus", "getuserdefaultlangid", "getcurrentprocess", "getacp", "raiselastoserror",
    "getlasterror", "oleuninitialize", "paramcount", "getprocessheap",
    "clrscr", "clreol", "nosound", "keypressed", "readkey", "wherex", "wherey",
    "normvideo", "highvideo", "lowvideo", "insline", "delline", "cseg", "dseg", "sseg", "sptr",
    "closegraph", "graphresult", "getmaxx", "getmaxy", "getmaxcolor", "cleardevice",
    "clearviewport", "dosexitcode", "envcount", "swapvectors", "memavail", "maxavail",
    "eoln", "seekeof", "seekeoln", "readln", "read", "beep", "abstract",
})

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
    "msgwaitformultipleobjects": intrinsic_win_api(
        "MsgWaitForMultipleObjects",
        "extern uint32_t MsgWaitForMultipleObjects(uint32_t Count, void *Handles, uint8_t WaitAll, uint32_t Timeout, uint32_t WakeMask);",
        LONGINT,
        (("val", LONGINT), ("ref", WORD), ("val", BOOLEAN), ("val", LONGINT), ("val", LONGINT)),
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
    "getdcex": intrinsic_win_api(
        "GetDCEx",
        "extern uint16_t GetDCEx(uint16_t Hwnd, uint16_t ClipRgn, uint32_t Flags);",
        WORD,
        (("val", WORD), ("val", WORD), ("val", LONGINT)),
    ),
    "releasedc": intrinsic_win_api(
        "ReleaseDC",
        "extern int ReleaseDC(uint16_t Hwnd, uint16_t DC);",
        INTEGER,
        (("val", WORD), ("val", WORD)),
    ),
    "format": intrinsic_format,
    "write": lambda tr, a: intrinsic_write(tr, a, False),
    "writeln": lambda tr, a: intrinsic_write(tr, a, True),
    "comparetext": intrinsic_win_api(
        "CompareText",
        "extern int CompareText(uint8_t *S1, uint8_t *S2);",
        INTEGER,
        (("str", STRING), ("str", STRING)),
    ),
    "ansicomparetext": intrinsic_win_api(
        "AnsiCompareText",
        "extern int AnsiCompareText(uint8_t *S1, uint8_t *S2);",
        INTEGER,
        (("str", STRING), ("str", STRING)),
    ),
    "sametext": intrinsic_win_api(
        "SameText",
        "extern uint8_t SameText(uint8_t *S1, uint8_t *S2);",
        BOOLEAN,
        (("str", STRING), ("str", STRING)),
    ),
    "comparemem": intrinsic_win_api(
        "CompareMem",
        "extern uint8_t CompareMem(void *P1, void *P2, int Length);",
        BOOLEAN,
        (("val", POINTER), ("val", POINTER), ("val", INTEGER)),
    ),
    "extractfileext": intrinsic_str_fn("ExtractFileExt"),
    "changefileext": intrinsic_win_api(
        "ChangeFileExt",
        "/* STRING RESULT */ extern void ChangeFileExt(uint8_t *Result, uint8_t *FileName, uint8_t *Ext);",
        STRING,
        (("str", STRING), ("str", STRING)),
    ),
    "formatdatetime": intrinsic_win_api(
        "FormatDateTime",
        "/* STRING RESULT */ extern void FormatDateTime(uint8_t *Result, uint8_t *Fmt, double Dt);",
        STRING,
        (("str", STRING), ("val", BUILTINS["double"])),
    ),
    "setwindowpos": intrinsic_win_api(
        "SetWindowPos",
        "extern uint8_t SetWindowPos(uint16_t Hwnd, uint16_t After, int X, int Y, int CX, int CY, uint16_t Flags);",
        BOOLEAN,
        (("val", WORD), ("val", WORD), ("val", INTEGER), ("val", INTEGER), ("val", INTEGER), ("val", INTEGER), ("val", WORD)),
    ),
    "queryperformancecounter": intrinsic_win_api(
        "QueryPerformanceCounter",
        "extern uint8_t QueryPerformanceCounter(int32_t *Counter);",
        BOOLEAN,
        (("ref", LONGINT),),
    ),
    "queryperformancefrequency": intrinsic_win_api(
        "QueryPerformanceFrequency",
        "extern uint8_t QueryPerformanceFrequency(int32_t *Freq);",
        BOOLEAN,
        (("ref", LONGINT),),
    ),
    "getobject": intrinsic_win_api(
        "GetObject",
        "extern int GetObject(uint16_t Obj, int Count, void *Buf);",
        INTEGER,
        (("val", WORD), ("val", INTEGER), ("val", POINTER)),
    ),
    "internetclosehandle": intrinsic_win_api(
        "InternetCloseHandle",
        "extern uint8_t InternetCloseHandle(void *H);",
        BOOLEAN,
        (("val", POINTER),),
    ),
    "internetopen": intrinsic_win_api(
        "InternetOpen",
        "extern void *InternetOpen(char *Agent, uint32_t AccessType, char *Proxy, char *Bypass, uint32_t Flags);",
        POINTER,
        (("val", BUILTINS["pchar"]), ("val", LONGINT), ("val", BUILTINS["pchar"]), ("val", BUILTINS["pchar"]), ("val", LONGINT)),
    ),
    "internetopenurl": intrinsic_win_api(
        "InternetOpenUrl",
        "extern void *InternetOpenUrl(void *Inet, char *Url, char *Headers, uint32_t HLen, uint32_t Flags, uint32_t Ctx);",
        POINTER,
        (("val", POINTER), ("val", BUILTINS["pchar"]), ("val", BUILTINS["pchar"]), ("val", LONGINT), ("val", LONGINT), ("val", LONGINT)),
    ),
    "internetreadfile": intrinsic_win_api(
        "InternetReadFile",
        "extern uint8_t InternetReadFile(void *File, void *Buf, uint32_t ToRead, uint32_t *Read);",
        BOOLEAN,
        (("val", POINTER), ("val", POINTER), ("val", LONGINT), ("ref", LONGINT)),
    ),
    "httpqueryinfo": intrinsic_win_api(
        "HttpQueryInfo",
        "extern uint8_t HttpQueryInfo(void *Req, uint32_t Level, void *Buf, uint32_t *Len, uint32_t *Idx);",
        BOOLEAN,
        (("val", POINTER), ("val", LONGINT), ("val", POINTER), ("ref", LONGINT), ("ref", LONGINT)),
    ),
    # Additional SysUtils, RTL, Math, Win32, GDI, Shell, and WinSock APIs
    "getenvironmentvariable": intrinsic_get_env,
    "str": intrinsic_str_conv,
    "strpas": intrinsic_strpas,
    "typeinfo": intrinsic_typeinfo,
    "assert": intrinsic_assert,
    "unpacktime": intrinsic_ext_api("UnpackTime", Type("void", 0)),
    "packtime": intrinsic_ext_api("PackTime", Type("void", 0)),
    **{n.lower(): intrinsic_str_fn(n) for n in (
        "ExpandFileName", "ExtractFileDrive", "AnsiLowerCase", "AnsiUpperCase",
        "TrimLeft", "TrimRight", "ExcludeTrailingPathDelimiter", "UTF8Decode",
    )},
    **{n.lower(): intrinsic_ext_api(n, STRING, string_result=True) for n in (
        "StringOfChar", "StringReplace", "LoadStr", "FmtLoadStr", "SysErrorMessage", "IntToHex", "ParamStr",
        "FExpand", "FSearch", "EnvStr", "GetEnv", "GraphErrorMsg", "FloatToStr", "FormatFloat",
    )},
    **{n.lower(): intrinsic_ext_api(n, Type("void", 0)) for n in (
        "Abort", "SetString", "UniqueString", "Finalize", "Initialize", "ReallocMem", "Truncate",
        "RaiseLastOSError", "OutputDebugString", "DragAcceptFiles", "DragFinish", "GdiFlush",
        "FD_ZERO", "FD_SET", "FD_CLR", "CoUninitialize", "OleUninitialize", "DeallocateHWnd",
        "RegisterIntegerConsts",
        "Val", "Intr", "MsDos", "FSplit", "GetDir", "ChDir", "MkDir", "RmDir",
        "GetDate", "SetDate", "GetTime", "SetTime", "GetFTime", "SetFTime", "GetFAttr", "SetFAttr",
        "Exec", "SwapVectors", "Keep", "GetIntVec", "SetIntVec",
        "GotoXY", "ClrScr", "ClrEol", "TextColor", "TextBackground", "Delay", "Sound", "NoSound",
        "Window", "NormVideo", "HighVideo", "LowVideo", "TextMode", "InsLine", "DelLine", "AssignCrt",
        "SetColor", "SetFillStyle", "SetLineStyle", "SetTextStyle", "SetTextJustify",
        "PutPixel", "MoveTo", "Rectangle", "Bar", "Bar3D", "Circle", "Arc", "DrawPoly", "FillPoly",
        "FloodFill", "OutText", "OutTextXY", "InitGraph", "CloseGraph", "DetectGraph",
        "ClearDevice", "ClearViewPort", "SetViewPort", "SetActivePage", "SetVisualPage",
        "GetImage", "PutImage", "SetRGBPalette", "SetPalette", "Line", "LineRel", "MoveRel",
        "ShowMessage", "RegisterComponents", "DecodeDate", "DecodeTime",
        "Flush", "Append", "Erase", "Rename", "Mark", "Release",
        "FillEllipse", "Beep", "DisposeStr", "Abstract",
    )},
    **{n.lower(): intrinsic_ext_api(n, BOOLEAN) for n in (
        "IsRectEmpty", "EqualRect", "UnionRect", "CopyFile", "MoveFile", "MoveFileEx", "RenameFile", "RemoveDir",
        "GetDiskFreeSpaceEx", "SetViewportOrgEx", "ReleaseCapture", "PlayMetaFile", "VirtualProtect",
        "WritePrivateProfileString", "TranslateMessage", "KeyPressed", "CharInSet", "Eoln", "SeekEof", "SeekEoln",
        "SetEvent", "ResetEvent", "TerminateProcess", "GetExitCodeProcess", "SetFileAttributes",
        "SetEnvironmentVariable", "HeapFree", "FreeResource", "PeekMessage",
        "ClientToScreen", "ScreenToClient",
        "InvalidateRect", "SetForegroundWindow", "IsIconic", "IsWindow",
        "IsWindowVisible", "ShowWindow", "ShowOwnedPopups", "FlashWindow", "UpdateWindow",
        "MoveToEx", "LineTo", "GetCurrentPositionEx", "UnrealizeObject",
        "DeleteMetaFile", "DestroyIcon", "DrawIcon", "RestoreDC",
        "FillRect", "FrameRect", "Ellipse", "Polyline", "PatBlt",
        "SetViewportExtEx", "SetWindowExtEx", "GetViewportOrgEx", "SetBrushOrgEx",
        "GetTextMetrics", "SetHandleInformation",
        "AdjustWindowRectEx", "InternetSetOption", "TrackMouseEvent",
        "ReadFile", "WriteFile", "Win32Check", "SystemParametersInfo",
        "GetCharABCWidthsW", "GetTextExtentPoint", "GetTextExtentPoint32",
        "GetTextExtentPoint32W", "ExtTextOut", "ExtTextOutW", "GetGlyphIndicesW",
        "GetMonitorInfo", "FD_ISSET", "FreeLibrary", "VirtualFree", "UnlockResource",
        "CreateProcessW", "EndPaint",
    )},
    **{n.lower(): intrinsic_ext_api(n, BUILTINS["double"]) for n in (
        "Now", "Time", "Pi", "ArcTan", "Ln", "Exp", "Frac", "Int",
        "EncodeDate", "EncodeTime", "StrToFloat", "StrToFloatDef",
    )},
    **{n.lower(): intrinsic_ext_api(n, BUILTINS["pchar"]) for n in (
        "StrPLCopy", "StrCopy", "inet_ntoa",
    )},
    **{n.lower(): intrinsic_ext_api(n, POINTER) for n in (
        "AllocMem", "GetProcAddress", "LockResource", "VirtualAlloc",
        "gethostbyname", "GlobalLock", "NewStr",
    )},
    **{n.lower(): intrinsic_ext_api(n, BUILTINS["tpoint"]) for n in (
        "Point", "SmallPointToPoint",
    )},
    **{n.lower(): intrinsic_ext_api(n, LONGINT) for n in (
        "CompareStr", "StrLComp", "StrIComp", "StrLen", "StrToIntDef", "StrToInt64Def", "LastDelimiter",
        "FileAge", "Max", "Min", "GetRValue", "GetGValue", "GetBValue", "RGB", "ParamCount",
        "Seg", "Ofs", "CSeg", "DSeg", "SSeg", "SPtr", "ReadKey", "WhereX", "WhereY",
        "GraphResult", "GetMaxX", "GetMaxY", "GetMaxColor", "GetColor", "ImageSize",
        "RegisterBGIDriver", "RegisterBGIFont", "DosExitCode", "EnvCount", "DiskFree", "DiskSize",
        "MemAvail", "MaxAvail", "FilePos",
        "HiWord", "LoWord", "MakeLong", "MakeLParam", "MakeWParam",
        "GetLastError", "SetErrorMode", "GetProcessHeap",
        "GetTempPath", "GetTempFileName", "GetCurrentProcessId", "GetCurrentThreadId",
        "GetCurrentProcess", "GetModuleHandle", "GetDriveType", "GetUserDefaultLangID",
        "GetStdHandle", "GetACP", "GetPrivateProfileInt", "GetPrivateProfileString", "OleInitialize", "ShellExecute",
        "GetWindowsDirectory", "GetSystemDirectory",
        "GetFileAttributes", "CreateFile", "GetFileSize", "SetFilePointer",
        "CreateEvent", "CreateProcess", "WaitForMultipleObjects",
        "GlobalAlloc", "GlobalFree", "GlobalUnlock", "GlobalSize",
        "LoadLibrary", "FindResource", "LoadResource", "SizeofResource",
        "InterlockedIncrement", "InterlockedDecrement", "InterlockedExchange",
        "MultiByteToWideChar", "WideCharToMultiByte", "CoInitialize",
        "SetTextColor", "GetTextColor", "SetBkColor", "GetBkColor", "SetBkMode", "GetBkMode",
        "SetTextAlign", "BeginPaint", "GetFocus", "GetStockObject",
        "SaveDC", "SetMapMode", "GetMapMode", "GetDeviceCaps", "GetSysColor",
        "CreateSolidBrush", "CreateBrushIndirect", "CreatePen", "CreatePenIndirect",
        "CreateFont", "CreateFontIndirect",
        "CreateBitmap", "CreateCompatibleBitmap", "CreateDIBitmap", "CreateDIBSection", "CreateIcon", "LoadIcon",
        "GetBitmapBits", "GetDIBits", "CreatePalette",
        "SelectPalette", "RealizePalette", "CopyMetaFile", "SetMetaFileBitsBetter",
        "GetMetaFileBits", "DrawText", "SetROP2",
        "GetKeyState", "GetAsyncKeyState", "WindowFromPoint", "GetForegroundWindow", "GetParent",
        "SetCapture", "ResumeThread",
        "SendMessageW", "DefWindowProc", "DispatchMessage", "SetWindowLong", "GetWindowLong",
        "GetWindowThreadProcessId", "CreateWindow", "CreateWindowEx", "DestroyWindow", "AllocateHWnd",
        "MonitorFromRect", "MonitorFromWindow", "DragQueryFile", "AddFontMemResourceEx",
        "WSAStartup", "WSACleanup", "WSAGetLastError", "WSAAsyncSelect", "socket", "closesocket", "shutdown",
        "bind", "listen", "accept", "connect", "send", "recv", "sendto", "recvfrom",
        "select", "setsockopt", "getsockopt", "ioctlsocket", "htons", "htonl",
        "ntohs", "ntohl", "inet_addr", "gethostname", "SHBrowseForFolder",
        "SHGetPathFromIDList", "CoTaskMemFree", "timeBeginPeriod", "timeEndPeriod",
    )},
}
