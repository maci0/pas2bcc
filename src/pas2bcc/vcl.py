"""Delphi 1 VCL property, member, and method lowering matching `vcl.h`."""

from __future__ import annotations

from typing import TYPE_CHECKING, Any

from pas2bcc.intrinsics import Unsupported
from pas2bcc.sema import (
    BOOLEAN,
    BUILTINS,
    BYTE,
    INTEGER,
    LONGINT,
    POINTER,
    STRING,
    WORD,
    Type,
)

if TYPE_CHECKING:
    from pas2bcc.translate import Translator


def vcl_chain(tr: Translator, t: Type) -> set[str]:
    names: set[str] = set()
    cur: Type | None = t
    while cur is not None:
        if cur.name:
            names.add(cur.name.lower())
        if cur.kind != "class":
            break
        cur = cur.parent
    return names

def vcl_has_member(tr: Translator, t: Type, key: str) -> bool:
    if t.is_object:
        return False
    chain = tr.vcl_chain(t)
    if chain & {"tform", "tcontrol", "twincontrol", "tcustomcontrol", "tgraphiccontrol",
                "timage", "tpanel", "tedit", "tcustomedit", "tbutton", "tlabel", "tspeedbutton"}:
        if key in ("left", "top", "width", "height", "visible", "enabled", "refresh", "hide", "show",
                   "bringtofront", "sendtoback", "clientwidth", "clientheight", "clientrect", "boundsrect",
                   "focused", "repaint", "invalidate", "setfocus", "setbounds", "tag", "parent",
                   "caption", "text", "color", "cursor", "handle", "handleallocated", "font", "canvas",
                   "brush", "mousecapture", "componentstate", "controlstyle", "controlstate",
                   "perform", "screentoclient", "clienttoscreen", "onhide", "onshow", "onclose",
                   "oncreate", "ondestroy", "onresize", "onpaint", "onkeydown", "onkeyup", "onkeypress",
                   "onmousedown", "onmouseup", "onmousemove", "onclick", "bounds",
                   "createparams", "createwnd", "destroywnd", "wndproc", "defaulthandler", "doublebuffered"):
            return True
        if key in ("close", "windowstate", "borderstyle", "bordericons", "position", "modalresult", "showmodal",
                   "activecontrol", "keypreview", "pixelsperinch", "release", "icon") and "tform" in chain:
            return True
        if key in ("picture", "stretch") and "timage" in chain:
            return True
        if key in ("selstart", "sellength", "seltext", "maxlength", "selectall", "readonly",
                   "modified", "borderstyle", "passwordchar") and (chain & {"tedit", "tcustomedit"}):
            return True
    if chain & {"tcomponent", "tform", "tcontrol", "twincontrol", "tcustomcontrol", "tgraphiccontrol",
                "timage", "tpanel", "tedit", "tcustomedit", "tbutton", "tlabel", "tspeedbutton",
                "ttimer", "tmediaplayer", "tapplication"}:
        if key in ("owner", "components", "componentcount", "name", "tag"):
            return True
    if "tthread" in chain and key in ("terminated", "freeonterminate", "priority", "suspended",
                                      "handle", "threadid", "returnvalue", "onterminate",
                                      "resume", "suspend", "terminate", "waitfor", "synchronize"):
        return True
    if "tbitmap" in chain and key in ("canvas", "width", "height", "loadfromfile", "assign",
                                      "pixelformat", "handle", "palette", "scanline", "transparentcolor"):
        return True
    if "tpicture" in chain and key in ("graphic", "width", "height", "loadfromfile", "assign"):
        return True
    if "ttimer" in chain and key in ("enabled", "interval", "tag"):
        return True
    if "tmediaplayer" in chain and key in ("open", "close", "play", "stop", "eject", "position", "length", "mode",
                                           "filename", "error", "deviceid", "displayrect", "tag"):
        return True
    if "tcanvas" in chain and key in ("handle", "brush", "pen", "font", "copymode", "cliprect", "pixels"):
        return True
    if chain & {"tlist", "tstrings", "tstringlist"} and key in ("list", "items", "capacity", "count", "add", "delete",
                                                                 "clear", "indexof", "remove", "pack", "text"):
        return True
    if chain & {"tstream", "tmemorystream", "tfilestream"} and key in ("size", "position", "read", "write", "seek"):
        return True
    if key in ("free", "classtype", "classname", "inheritsfrom", "dispatch"):
        return True
    return False

def vcl_assign(tr: Translator, lhs: Any, rhs: Any) -> str | None:
    """Emit VCL property setter calls matching `vcl.h` when assigning to known VCL properties."""
    saved = tr._snapshot()
    if lhs[0] == "index" and len(lhs[2]) == 1:
        try:
            text, t = tr.expr(lhs[1], None)
        except Unsupported:
            tr._restore(saved)
            return None
        if t.kind in ("class", "external") and not t.is_object:
            chain = tr.vcl_chain(t)
            if chain & {"tstrings", "tstringlist"}:
                idx, _ = tr.expr(lhs[2][0], INTEGER)
                val = tr.string(rhs)
                tr.out.externs["TStrings__Put"] = "extern void TStrings__Put(int Index, uint8_t *Value, void *Self);"
                return f"TStrings__Put({idx}, {val}, {text});"
            if "tlist" in chain:
                idx, _ = tr.expr(lhs[2][0], INTEGER)
                val, _ = tr.expr(rhs, POINTER)
                tr.out.externs["TList__Put"] = "extern void TList__Put(int Index, void *Item, void *Self);"
                return f"TList__Put({idx}, {val}, {text});"
        tr._restore(saved)
        return None

    text = None
    t = None
    if lhs[0] == "field":
        base, attr = lhs[1], lhs[2].lower()
        try:
            if base == ("name", "Self"):
                if tr.method_class is None:
                    return None
                text, t = "Self", tr.method_class
            else:
                text, t = tr.expr(base, None)
        except Unsupported:
            tr._restore(saved)
            return None
    elif lhs[0] == "name":
        attr = lhs[1].lower()
        if attr in tr.locals:
            return None
        for wtext, wt in reversed(tr.withs):
            if attr in wt.fields:
                return None
            if wt.kind in ("class", "external") and not wt.is_object and tr.vcl_has_member(wt, attr):
                text, t = wtext, wt
                break
        if text is None and tr.method_class is not None \
                and attr not in tr.method_class.fields and tr.vcl_has_member(tr.method_class, attr):
            text, t = "Self", tr.method_class
        if text is None or t is None:
            return None
    else:
        return None
    if t.kind not in ("class", "external") or t.is_object:
        tr._restore(saved)
        return None
    chain = tr.vcl_chain(t)
    if "tbitmap" in chain and attr in ("width", "height"):
        val, _ = tr.expr(rhs, INTEGER)
        slot = "0x28" if attr == "width" else "0x24"
        return f"(*(void (**)(int, void *))(*(uint8_t **){tr.paren(text)} + {slot}))({val}, {text});"
    if "tmediaplayer" in chain and attr == "displayrect":
        val, _ = tr.expr(rhs, BUILTINS["trect"])
        tr.out.externs["TMediaPlayer__SetDisplayRect"] = "extern void TMediaPlayer__SetDisplayRect(struct TRect *Value, void *Self);"
        return f"TMediaPlayer__SetDisplayRect({tr.address(val)}, {text});"
    if "tapplication" in chain and attr == "onactivate":
        tr.out.externs["pas_TMethod"] = "struct pas_TMethod { void *Code; void *Self; };"
        if rhs == ("nil",):
            return f"(*(struct pas_TMethod *)((uint8_t *){tr.paren(text)} + 149)).Code = 0; (*(struct pas_TMethod *)((uint8_t *){tr.paren(text)} + 149)).Self = 0;"
        if (mp := tr.method_ptr(rhs)) is not None:
            code_ptr, self_ptr = mp
            return f"(*(struct pas_TMethod *)((uint8_t *){tr.paren(text)} + 149)).Code = (void *){code_ptr}; (*(struct pas_TMethod *)((uint8_t *){tr.paren(text)} + 149)).Self = {self_ptr};"
    if chain & {"tstrings", "tstringlist"}:
        if attr == "text":
            val = tr.string(rhs)
            tr.out.externs["TStrings__SetText"] = "extern void TStrings__SetText(uint8_t *Value, void *Self);"
            return f"TStrings__SetText({val}, {text});"
        if attr == "capacity":
            val, _ = tr.expr(rhs, INTEGER)
            tr.out.externs["TStringList__SetCapacity"] = "extern void TStringList__SetCapacity(int Value, void *Self);"
            return f"TStringList__SetCapacity({val}, {text});"
    if "ttimer" in chain and attr in ("enabled", "interval"):
        if attr == "enabled":
            val, _ = tr.expr(rhs, BOOLEAN)
            tr.out.externs["TTimer__SetEnabled"] = "extern void TTimer__SetEnabled(uint8_t Value, void *Self);"
            return f"TTimer__SetEnabled({val}, {text});"
        val, _ = tr.expr(rhs, WORD)
        tr.out.externs["TTimer__SetInterval"] = "extern void TTimer__SetInterval(uint16_t Value, void *Self);"
        return f"TTimer__SetInterval({val}, {text});"
    if "tscreen" in chain and attr == "cursor":
        val, _ = tr.expr(rhs, INTEGER)
        tr.out.externs["TScreen__SetCursor"] = "extern void TScreen__SetCursor(int Value, void *Self);"
        return f"TScreen__SetCursor({val}, {text});"
    if "timage" in chain and attr == "stretch":
        val, _ = tr.expr(rhs, BOOLEAN)
        tr.out.externs["TImage__SetStretch"] = "extern void TImage__SetStretch(uint8_t Value, void *Self);"
        return f"TImage__SetStretch({val}, {text});"
    if "tpicture" in chain and attr == "graphic":
        val, _ = tr.expr(rhs, POINTER)
        tr.out.externs["TPicture__SetGraphic"] = "extern void TPicture__SetGraphic(void *Value, void *Self);"
        return f"TPicture__SetGraphic({val}, {text});"
    if "tform" in chain and attr in ("visible", "clientwidth", "clientheight", "windowstate"):
        fn, ctype, want = {
            "visible": ("TForm__SetVisible", "uint8_t", BOOLEAN),
            "clientwidth": ("TForm__SetClientWidth", "int", INTEGER),
            "clientheight": ("TForm__SetClientHeight", "int", INTEGER),
            "windowstate": ("TForm__SetWindowState", "uint8_t", BYTE),
        }[attr]
        val, _ = tr.expr(rhs, want)
        tr.out.externs[fn] = f"extern void {fn}({ctype} Value, void *Self);"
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
            val, _ = tr.expr(rhs, want)
            tr.out.externs[fn] = f"extern void {fn}({ctype} Value, void *Self);"
            return f"{fn}({val}, {text});"
        if attr in ("caption", "text"):
            val = tr.string(rhs)
            tr.out.externs["TControl__SetText"] = "extern void TControl__SetText(uint8_t *Value, void *Self);"
            return f"TControl__SetText({val}, {text});"
    tr._restore(saved)
    return None

def vcl_member(tr: Translator, text: str, t: Type, key: str) -> tuple[str, Type] | None:
    """Exact Delphi 1 VCL fields and zero-arg methods matching `vcl.h`."""
    chain = tr.vcl_chain(t)
    if "tbitmap" in chain:
        if key == "canvas":
            tr.out.externs["TBitmap__GetCanvas"] = "extern void *TBitmap__GetCanvas(void *Self);"
            return f"TBitmap__GetCanvas({text})", BUILTINS["tcanvas"]
        if key == "width":
            return f"(*(int (**)(void *))(*(uint8_t **){tr.paren(text)} + 0x1C))({text})", INTEGER
        if key == "height":
            return f"(*(int (**)(void *))(*(uint8_t **){tr.paren(text)} + 0x18))({text})", INTEGER
    if "tcanvas" in chain and key == "handle":
        tr.out.externs["TCanvas__GetHandle"] = "extern uint16_t TCanvas__GetHandle(void *Self);"
        return f"TCanvas__GetHandle({text})", WORD
    if "tpicture" in chain:
        if key == "graphic":
            return f"(*(void **)((uint8_t *){tr.paren(text)} + 4))", BUILTINS["tbitmap"]
        if key == "width":
            tr.out.externs["TPicture__GetWidth"] = "extern int TPicture__GetWidth(void *Self);"
            return f"TPicture__GetWidth({text})", INTEGER
        if key == "height":
            tr.out.externs["TPicture__GetHeight"] = "extern int TPicture__GetHeight(void *Self);"
            return f"TPicture__GetHeight({text})", INTEGER
    if "tapplication" in chain:
        if key in ("minimize", "restore", "processmessages", "terminate"):
            fn = {"minimize": "TApplication__Minimize", "restore": "TApplication__Restore",
                  "processmessages": "TApplication__ProcessMessages", "terminate": "TApplication__Terminate"}[key]
            tr.out.externs[fn] = f"extern void {fn}(void *Self);"
            return f"{fn}({text})", Type("void", 0)
        if key == "title":
            tr.out.externs["TApplication__GetTitle"] = "/* STRING RESULT */ extern void TApplication__GetTitle(uint8_t *Result, void *Self);"
            temp = tr.string_temp()
            tr.emit_before(f"TApplication__GetTitle({temp}, {text});")
            return temp, STRING
    if chain & {"tstrings", "tstringlist"}:
        if key == "count":
            tr.out.externs["TStrings__GetCount"] = "extern int TStrings__GetCount(void *Self);"
            return f"TStrings__GetCount({text})", INTEGER
        if key == "clear":
            tr.out.externs["TStrings__Clear"] = "extern void TStrings__Clear(void *Self);"
            return f"TStrings__Clear({text})", Type("void", 0)
        if key == "capacity":
            tr.out.externs["TStringList__GetCapacity"] = "extern int TStringList__GetCapacity(void *Self);"
            return f"TStringList__GetCapacity({text})", INTEGER
        if key == "text":
            tr.out.externs["TStrings__GetText"] = "/* STRING RESULT */ extern void TStrings__GetText(uint8_t *Result, void *Self);"
            temp = tr.string_temp()
            tr.emit_before(f"TStrings__GetText({temp}, {text});")
            return temp, STRING
    if "tlist" in chain:
        if key == "count":
            tr.out.externs["TList__GetCount"] = "extern int TList__GetCount(void *Self);"
            return f"TList__GetCount({text})", INTEGER
        if key == "clear":
            tr.out.externs["TList__Clear"] = "extern void TList__Clear(void *Self);"
            return f"TList__Clear({text})", Type("void", 0)
    if "tscreen" in chain:
        if key == "width":
            tr.out.externs["TScreen__GetWidth"] = "extern int TScreen__GetWidth(void *Self);"
            return f"TScreen__GetWidth({text})", INTEGER
        if key == "height":
            tr.out.externs["TScreen__GetHeight"] = "extern int TScreen__GetHeight(void *Self);"
            return f"TScreen__GetHeight({text})", INTEGER
    if chain & {"tform", "tcontrol", "twincontrol", "timage", "tpanel", "tedit", "tbutton", "tlabel", "tspeedbutton"}:
        if key in ("left", "top", "width", "height"):
            off = {"left": 0x1E, "top": 0x20, "width": 0x22, "height": 0x24}[key]
            return f"(*(int *)((uint8_t *){tr.paren(text)} + {hex(off)}))", INTEGER
        if key in ("visible", "enabled"):
            off = 0x29 if key == "visible" else 0x2A
            return f"(((uint8_t *){tr.paren(text)})[{hex(off)}])", BOOLEAN
        if key == "clientwidth":
            tr.out.externs["TControl__GetClientWidth"] = "extern int TControl__GetClientWidth(void *Self);"
            return f"TControl__GetClientWidth({text})", INTEGER
        if key == "clientheight":
            tr.out.externs["TControl__GetClientHeight"] = "extern int TControl__GetClientHeight(void *Self);"
            return f"TControl__GetClientHeight({text})", INTEGER
        if key == "focused":
            tr.out.externs["TWinControl__Focused"] = "extern uint8_t TWinControl__Focused(void *Self);"
            return f"TWinControl__Focused({text})", BOOLEAN
        if key in ("refresh", "hide", "show", "bringtofront"):
            is_form = "tform" in chain
            fn = {"refresh": "TControl__Refresh", "hide": "TForm__Hide" if is_form else "TControl__Hide",
                  "show": "TForm__Show" if is_form else "TControl__Show",
                  "bringtofront": "TControl__BringToFront"}[key]
            tr.out.externs[fn] = f"extern void {fn}(void *Self);"
            return f"{fn}({text})", Type("void", 0)
        if key == "repaint":
            return f"(*(void (**)(void *))(*(uint8_t **){tr.paren(text)} + 0x48))({text})", Type("void", 0)
        if key == "setfocus":
            return f"(*(void (**)(void *))(*(uint8_t **){tr.paren(text)} + 0x78))({text})", Type("void", 0)
        if key == "close" and "tform" in chain:
            tr.out.externs["TForm__Close"] = "extern void TForm__Close(void *Self);"
            return f"TForm__Close({text})", Type("void", 0)
        if key == "canvas" and "timage" in chain:
            tr.out.externs["TImage__GetCanvas"] = "extern void *TImage__GetCanvas(void *Self);"
            return f"TImage__GetCanvas({text})", BUILTINS["tcanvas"]
        if key == "canvas" and "tform" in chain:
            tr.out.externs["TForm__GetCanvas"] = "extern void *TForm__GetCanvas(void *Self);"
            return f"TForm__GetCanvas({text})", BUILTINS["tcanvas"]
        if key == "picture" and "timage" in chain:
            return f"(*(void **)((uint8_t *){tr.paren(text)} + 0x8E))", BUILTINS["tpicture"]
    if chain & {"tcomponent", "ttimer", "tform", "tcontrol", "twincontrol", "timage", "tpanel", "tedit", "tmediaplayer"}:
        if key == "tag":
            return f"(*(int32_t *)((uint8_t *){tr.paren(text)} + 0xC))", LONGINT
    if "ttimer" in chain:
        if key == "enabled":
            return f"(((uint8_t *){tr.paren(text)})[0x1A])", BOOLEAN
        if key == "interval":
            return f"(*(uint16_t *)((uint8_t *){tr.paren(text)} + 0x1C))", WORD
    if "tmediaplayer" in chain:
        if key in ("open", "close", "play", "stop", "eject"):
            fn = f"TMediaPlayer__{key.capitalize()}"
            tr.out.externs[fn] = f"extern void {fn}(void *Self);"
            return f"{fn}({text})", Type("void", 0)
        if key == "position":
            tr.out.externs["TMediaPlayer__GetPosition"] = "extern int32_t TMediaPlayer__GetPosition(void *Self);"
            return f"TMediaPlayer__GetPosition({text})", LONGINT
        if key == "length":
            tr.out.externs["TMediaPlayer__GetLength"] = "extern int32_t TMediaPlayer__GetLength(void *Self);"
            return f"TMediaPlayer__GetLength({text})", LONGINT
        if key == "mode":
            tr.out.externs["TMediaPlayer__GetMode"] = "extern uint8_t TMediaPlayer__GetMode(void *Self);"
            return f"TMediaPlayer__GetMode({text})", BYTE
        if key == "filename":
            return f"((uint8_t *){tr.paren(text)} + 0x1CB)", STRING
        if key == "error":
            return f"(*(int32_t *)((uint8_t *){tr.paren(text)} + 0x1BE))", LONGINT
        if key == "deviceid":
            return f"(*(uint16_t *)((uint8_t *){tr.paren(text)} + 0x1AF))", WORD
    return None

def vcl_method(tr: Translator, text: str, t: Type, key: str, values: list) -> tuple[str, Type] | None:
    if t.kind not in ("class", "external") or t.is_object:
        return None
    if key == "free" and not values:
        tr.out.externs["TObject__Free"] = "extern void TObject__Free(void *Self);"
        return f"TObject__Free({text})", Type("void", 0)
    chain = tr.vcl_chain(t)
    if not values and (vcl := tr.vcl_member(text, t, key)) is not None:
        return vcl
    if key == "assign" and len(values) == 1 and (chain & {"tbitmap", "tpicture", "tpersistent", "tstrings", "tstringlist"}):
        src, _ = tr.expr(values[0], POINTER)
        return f"(*(void (**)(void *, void *))(*(uint8_t **){tr.paren(text)} + 8))({src}, {text})", Type("void", 0)
    if "tcanvas" in chain and key == "draw" and len(values) == 3:
        x, _ = tr.expr(values[0], INTEGER)
        y, _ = tr.expr(values[1], INTEGER)
        g, _ = tr.expr(values[2], POINTER)
        tr.out.externs["TCanvas__Draw"] = "extern void TCanvas__Draw(int X, int Y, TObject Graphic, void *Self);"
        return f"TCanvas__Draw({x}, {y}, {g}, {text})", Type("void", 0)
    if "tpicture" in chain and key == "loadfromfile" and len(values) == 1:
        fn_arg = tr.string(values[0])
        tr.out.externs["TPicture__LoadFromFile"] = "extern void TPicture__LoadFromFile(uint8_t *FileName, void *Self);"
        return f"TPicture__LoadFromFile({fn_arg}, {text})", Type("void", 0)
    if "tbitmap" in chain and key == "loadfromfile" and len(values) == 1:
        fn_arg = tr.string(values[0])
        return f"(*(void (**)(uint8_t *, void *))(*(uint8_t **){tr.paren(text)} + 0x30))({fn_arg}, {text})", Type("void", 0)
    if chain & {"tstrings", "tstringlist"}:
        if key == "add" and len(values) == 1:
            s = tr.string(values[0])
            tr.out.externs["TStrings__Add"] = "extern int TStrings__Add(uint8_t *S, void *Self);"
            return f"TStrings__Add({s}, {text})", INTEGER
        if key == "addobject" and len(values) == 2:
            s = tr.string(values[0])
            obj, _ = tr.expr(values[1], POINTER)
            tr.out.externs["TStrings__AddObject"] = "extern int TStrings__AddObject(uint8_t *S, void *Obj, void *Self);"
            return f"TStrings__AddObject({s}, {obj}, {text})", INTEGER
        if key == "indexof" and len(values) == 1:
            s = tr.string(values[0])
            tr.out.externs["TStrings__IndexOf"] = "extern int TStrings__IndexOf(uint8_t *S, void *Self);"
            return f"TStrings__IndexOf({s}, {text})", INTEGER
        if key == "delete" and len(values) == 1:
            idx, _ = tr.expr(values[0], INTEGER)
            tr.out.externs["TStrings__Delete"] = "extern void TStrings__Delete(int Index, void *Self);"
            return f"TStrings__Delete({idx}, {text})", Type("void", 0)
    if "tlist" in chain:
        if key == "add" and len(values) == 1:
            item, _ = tr.expr(values[0], POINTER)
            tr.out.externs["TList__Add"] = "extern int TList__Add(void *Item, void *Self);"
            return f"TList__Add({item}, {text})", INTEGER
        if key == "remove" and len(values) == 1:
            item, _ = tr.expr(values[0], POINTER)
            tr.out.externs["TList__Remove"] = "extern int TList__Remove(void *Item, void *Self);"
            return f"TList__Remove({item}, {text})", INTEGER
        if key == "indexof" and len(values) == 1:
            item, _ = tr.expr(values[0], POINTER)
            tr.out.externs["TList__IndexOf"] = "extern int TList__IndexOf(void *Item, void *Self);"
            return f"TList__IndexOf({item}, {text})", INTEGER
        if key == "delete" and len(values) == 1:
            idx, _ = tr.expr(values[0], INTEGER)
            tr.out.externs["TList__Delete"] = "extern void TList__Delete(int Index, void *Self);"
            return f"TList__Delete({idx}, {text})", Type("void", 0)
    if chain & {"tcontrol", "tform", "twincontrol", "timage", "tpanel", "tedit", "tbutton", "tlabel", "tspeedbutton"}:
        if key == "setbounds" and len(values) == 4:
            a = [tr.expr(v, INTEGER)[0] for v in values]
            return f"(*(void (**)(int, int, int, int, void *))(*(uint8_t **){tr.paren(text)} + 0x4C))({', '.join([*a, text])})", Type("void", 0)
    return None
