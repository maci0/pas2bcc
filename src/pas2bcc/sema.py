"""Symbol resolution and Delphi 1 ({$A+}) type layout for parsed Pascal units.

Fields >=2 bytes align to even offsets; records containing one round size to even. Undeclared VCL/WinTypes
names become `external` types resolved lazily via `oracle.py`.
"""

from __future__ import annotations

from collections.abc import Collection, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from pas2bcc.pascal import Header, Param, Routine, Unit, parse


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
    is_subrange: bool = False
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
    "shortstring": STRING, "ansistring": STRING, "ansichar": CHAR,
    "currency": builtin("real", 8, name="Currency"),
    "pathstr": STRING, "dirstr": STRING, "namestr": STRING, "extstr": STRING, "comstr": STRING,
    "registers": Type("external", 20, name="Registers"),
    "datetime": Type("record", 12, name="DateTime"),
    "tguid": Type("record", 16, name="TGUID"),
    "variant": Type("external", 16, name="Variant"),
    "olevariant": Type("external", 16, name="OleVariant"),
    "iunknown": Type("external", 4, name="IUnknown"),
    "idispatch": Type("external", 4, name="IDispatch"),
    "iinterface": Type("external", 4, name="IInterface"),
    "pstring": Type("pointer", 4, target=STRING, name="PString"),
    "plongint": Type("pointer", 4, target=LONGINT, name="PLongInt"),
    "pinteger": Type("pointer", 4, target=INTEGER, name="PInteger"),
    "pword": Type("pointer", 4, target=WORD, name="PWord"),
    "pbyte": Type("pointer", 4, target=BYTE, name="PByte"),
    "pcardinal": Type("pointer", 4, target=WORD, name="PCardinal"),
    "plongword": Type("pointer", 4, target=builtin("int", 4, False, "LongWord"), name="PLongWord"),
    "pdword": Type("pointer", 4, target=builtin("int", 4, False, "DWORD"), name="PDWORD"),
    "pansichar": Type("pointer", 4, target=CHAR, name="PAnsiChar"),
    "int64": builtin("int", 4, True, "Int64"),
    "uint64": builtin("int", 4, False, "UInt64"),
    "tnotifyevent": Type("proc", 8, name="TNotifyEvent", of_object=True),
    # WinTypes/Win32 handles and VCL scalars the tree uses without declaring
    "dword": builtin("int", 4, False, "DWORD"), "longword": builtin("int", 4, False, "LongWord"),
    "tcolorref": builtin("int", 4, False, "TColorRef"), "hresult": LONGINT,
    "thandle": WORD, "hwnd": WORD, "hdc": WORD, "hbitmap": WORD, "hpalette": WORD, "hbrush": WORD,
    "hpen": WORD, "hfont": WORD, "hrgn": WORD, "hmenu": WORD, "hicon": WORD, "hcursor": WORD,
    "hgdiobj": WORD,
    "hinstance": WORD, "hglobal": WORD, "hmetafile": WORD, "hmodule": WORD, "hrsrc": WORD,
    "haccel": WORD, "hdrop": WORD, "hmonitor": WORD, "bool": WORD, "uint": WORD,
    "colorref": builtin("int", 4, False, "COLORREF"), "wparam": WORD, "lparam": LONGINT,
    "lresult": LONGINT, "size_t": LONGINT, "nativeint": LONGINT, "nativeuint": LONGINT,
    "widechar": WORD, "pwidechar": Type("pointer", 4, target=WORD, name="PWideChar"),
    "widestring": STRING, "unicodestring": STRING, "rawbytestring": STRING,
    "tbytes": Type("array", 4, target=BYTE, name="TBytes", lo=0, hi=-1),
    "pbytearray": Type("pointer", 4, target=Type("array", 32768, target=BYTE, lo=0, hi=32767), name="PByteArray"),
    "tbytearray": Type("array", 32768, target=BYTE, lo=0, hi=32767, name="TByteArray"),
    "pwordarray": Type("pointer", 4, target=Type("array", 32768, target=WORD, lo=0, hi=16383), name="PWordArray"),
    "pintegerarray": Type("pointer", 4, target=Type("array", 32768, target=INTEGER, lo=0, hi=16383), name="PIntegerArray"),
    "tcolor": builtin("int", 4, True, "TColor"), "tmodalresult": WORD,
    "talignment": Type("enum", 1, name="TAlignment", lo=0, hi=2),
    "ttextrec": Type("record", 256, name="TTextRec"),
    "textrec": Type("record", 256, name="TextRec"),
    "tfilerec": Type("record", 128, name="TFileRec"),
    "tshiftstate": Type("set", 1, name="TShiftState"), "tcloseaction": Type("enum", 1, name="TCloseAction"),
    "tmousebutton": Type("enum", 1, name="TMouseButton"),
    "tpoint": Type("record", 4, name="TPoint", fields={"x": (0, INTEGER), "y": (2, INTEGER)}),
    "trect": Type("record", 8, name="TRect", fields={"left": (0, INTEGER), "top": (2, INTEGER),
                                                  "right": (4, INTEGER), "bottom": (6, INTEGER)}),
    "trgbquad": Type("record", 4, name="TRGBQuad", fields={"rgbblue": (0, BYTE), "rgbgreen": (1, BYTE),
                                                           "rgbred": (2, BYTE), "rgbreserved": (3, BYTE)}),
    "trgbtriple": Type("record", 3, name="TRGBTriple", fields={"rgbtblue": (0, BYTE), "rgbtgreen": (1, BYTE),
                                                               "rgbtred": (2, BYTE)}),
    "prect": Type("pointer", 4, name="PRect"),
    "tmethod": Type("record", 8, name="TMethod", fields={"code": (0, POINTER), "data": (4, POINTER)}),
    "tsearchrec": Type("record", 44, name="TSearchRec", fields={
        "fill": (0, Type("array", 21, target=BYTE, lo=0, hi=20)),
        "attr": (21, BYTE),
        "time": (22, LONGINT),
        "size": (26, LONGINT),
        "name": (30, Type("string", 13, hi=12)),
    }),
    # Standard VCL/Win32 class and external struct types (used when RTL/VCL units aren't parsed)
    **{n.lower(): Type("external", 4, name=n) for n in (
        "TObject", "TPersistent", "TComponent", "TControl", "TWinControl", "TForm",
        "TImage", "TTimer", "TMediaPlayer", "TBitmap", "TCanvas", "TPicture",
        "TPanel", "TEdit", "TButton", "TLabel", "TSpeedButton", "TList",
        "TStrings", "TStringList", "TStream", "TFileStream", "TMemoryStream",
        "TCustomMemoryStream", "THandleStream", "TResourceStream",
        "TThread", "TApplication", "TScreen", "Exception",
        "TCustomControl", "TGraphicControl", "TCustomForm", "TCustomPanel",
        "TGraphic", "TFont", "TBrush", "TPen", "TIcon",
        "TIniFile", "TCustomIniFile", "TMemIniFile", "TInterfacedObject",
        "TCustomEdit", "TScrollBox", "TPaintBox", "TClass",
        "TCommonDialog", "TOpenDialog", "TSaveDialog", "TCheckBox", "TListBox", "TJPEGImage",
        "TMenuItem", "TMainMenu", "TPopupMenu", "TView", "TGroup", "TWindow", "TDialog", "TApplication",
        "EInvalidOperation", "EOutOfResources", "EOutOfMemory", "EInOutError", "EStreamError",
        "EFOpenError", "EFCreateError", "EAbort", "EOSError", "EInvalidGraphic", "EInvalidGraphicOperation",
        "TBitmapInfoHeader", "PBitmapInfoHeader", "TBitmapInfo", "PBitmapInfo", "TBitmapCoreHeader", "TBitmapFileHeader",
        "TImageDosHeader", "PImageDosHeader", "TImageNtHeaders", "PImageNtHeaders",
        "TImageFileHeader", "PImageFileHeader", "TImageOptionalHeader", "PImageOptionalHeader",
        "TImageSectionHeader", "PImageSectionHeader", "TMetaFilePict", "PMetaFilePict",
        "TLogPalette", "PLogPalette", "TPaletteEntry", "TLogFont", "TLogBrush", "TLogPen",
        "TFiler", "TProcessInformation", "TStartupInfo", "TSecurityAttributes",
        "TMessage", "TWMMouse", "TWMMouseWheel", "TWMKey", "TWMNCHitTest", "TWMSize",
        "TCreateParams", "TSmallPoint", "TMonitorInfo", "TWSAData", "TSockAddrIn",
        "TSockAddr", "TInAddr", "TFDSet", "TTimeVal", "TABC", "TBrowseInfo", "PItemIDList",
    )},
}
BUILTINS["ppoint"] = Type("pointer", 4, target=BUILTINS["tpoint"], name="PPoint")
BUILTINS["prect"].target = BUILTINS["trect"]
BUILTINS["searchrec"] = BUILTINS["tsearchrec"]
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
    # Win16/Win32 WinTypes & SysUtils file/color/font constants
    "lf_facesize": (32, INTEGER), "max_path": (260, INTEGER),
    "color_scrollbar": (0, INTEGER), "color_background": (1, INTEGER), "color_activecaption": (2, INTEGER),
    "color_inactivecaption": (3, INTEGER), "color_menu": (4, INTEGER), "color_window": (5, INTEGER),
    "color_windowframe": (6, INTEGER), "color_menutext": (7, INTEGER), "color_windowtext": (8, INTEGER),
    "color_captiontext": (9, INTEGER), "color_activeborder": (10, INTEGER), "color_inactiveborder": (11, INTEGER),
    "color_appworkspace": (12, INTEGER), "color_highlight": (13, INTEGER), "color_highlighttext": (14, INTEGER),
    "color_btnface": (15, INTEGER), "color_btnshadow": (16, INTEGER), "color_graytext": (17, INTEGER),
    "color_btntext": (18, INTEGER), "color_inactivecaptiontext": (19, INTEGER), "color_btnhighlight": (20, INTEGER),
    "color_endcolors": (20, INTEGER),
    "fmopenread": (0x0000, WORD), "fmopenwrite": (0x0001, WORD), "fmopenreadwrite": (0x0002, WORD),
    "fmsharecompat": (0x0000, WORD), "fmshareexclusive": (0x0010, WORD), "fmsharedenywrite": (0x0020, WORD),
    "fmsharedenyread": (0x0030, WORD), "fmsharedenynone": (0x0040, WORD), "fmcreate": (0xFFFF, WORD),
    "sofrombeginning": (0, WORD), "sofromcurrent": (1, WORD), "sofromend": (2, WORD),
    "hwnd_top": (0, WORD), "hwnd_bottom": (1, WORD), "hwnd_topmost": (-1, INTEGER), "hwnd_notopmost": (-2, INTEGER),
    "swp_nosize": (1, WORD), "swp_nomove": (2, WORD), "swp_nozorder": (4, WORD),
    "swp_noredraw": (8, WORD), "swp_noactivate": (0x10, WORD), "swp_framechanged": (0x20, WORD),
    "swp_showwindow": (0x40, WORD), "swp_hidewindow": (0x80, WORD),
    "infinite": (-1, LONGINT), "wait_object_0": (0, LONGINT), "wait_timeout": (258, LONGINT),
    "dib_rgb_colors": (0, WORD), "bi_rgb": (0, LONGINT),
    "wm_user": (0x0400, WORD), "wm_app": (0x8000, WORD), "wm_close": (0x0010, WORD), "wm_destroy": (0x0002, WORD),
    "wm_erasebkgnd": (0x0014, WORD), "wm_keydown": (0x0100, WORD), "wm_keyup": (0x0101, WORD),
    "wm_syscommand": (0x0112, WORD), "wm_copydata": (0x004A, WORD), "wm_dpichanged": (0x02E0, WORD),
    "sm_cxscreen": (0, INTEGER), "sm_cyscreen": (1, INTEGER), "sm_cxframe": (32, INTEGER), "sm_cyframe": (33, INTEGER),
    "sm_cycaption": (4, INTEGER), "sm_cxborder": (5, INTEGER), "sm_cyborder": (6, INTEGER),
    "sw_hide": (0, INTEGER), "sw_shownormal": (1, INTEGER), "sw_normal": (1, INTEGER),
    "sw_showminimized": (2, INTEGER), "sw_showmaximized": (3, INTEGER), "sw_maximize": (3, INTEGER),
    "sw_shownoactivate": (4, INTEGER), "sw_show": (5, INTEGER), "sw_showminnoactive": (7, INTEGER),
    "sw_showna": (8, INTEGER), "sw_restore": (9, INTEGER), "sw_showdefault": (10, INTEGER),
    "transparent": (1, INTEGER), "opaque": (2, INTEGER), "dt_left": (0, WORD), "dt_center": (1, WORD),
    "dt_right": (2, WORD), "dt_vcenter": (4, WORD), "dt_wordbreak": (0x10, WORD), "dt_singleline": (0x20, WORD),
    "dt_calcrect": (0x400, WORD), "dt_noprefix": (0x800, WORD), "dt_end_ellipsis": (0x8000, WORD),
    "clblack": (0x000000, LONGINT), "clwhite": (0xFFFFFF, LONGINT), "clred": (0x0000FF, LONGINT),
    "clgreen": (0x008000, LONGINT), "clblue": (0xFF0000, LONGINT), "clgray": (0x808080, LONGINT),
    "clsilver": (0xC0C0C0, LONGINT), "clnone": (0x1FFFFFFF, LONGINT), "cldefault": (0x20000000, LONGINT),
    "mb_yesno": (4, WORD), "mb_iconerror": (0x10, WORD), "mb_iconwarning": (0x30, WORD),
    "mb_iconinformation": (0x40, WORD), "idyes": (6, INTEGER), "idno": (7, INTEGER), "idok": (1, INTEGER), "idcancel": (2, INTEGER),
    "af_inet": (2, WORD), "sock_stream": (1, WORD), "sock_dgram": (2, WORD), "ipproto_tcp": (6, WORD),
    "ipproto_udp": (17, WORD), "sol_socket": (0xFFFF, WORD), "so_reuseaddr": (4, WORD), "so_broadcast": (0x20, WORD),
    "fionbio": (-2147195266, LONGINT), "inaddr_any": (0, LONGINT), "inaddr_none": (-1, LONGINT),
    "socket_error": (-1, LONGINT), "wsaewouldblock": (10035, INTEGER),
    "internet_open_type_preconfig": (0, LONGINT), "internet_flag_reload": (-2147483648, LONGINT),
    "internet_flag_no_cache_write": (0x04000000, LONGINT), "internet_flag_secure": (0x00800000, LONGINT),
    "http_query_status_code": (19, LONGINT), "http_query_flag_number": (0x20000000, LONGINT),
    "http_query_content_length": (5, LONGINT),
    # Additional VCL, Graphics, Win32, GDI, Shell, and WinSock constants
    "pfdevice": (0, BYTE), "pf1bit": (1, BYTE), "pf4bit": (2, BYTE), "pf8bit": (3, BYTE),
    "pf15bit": (4, BYTE), "pf16bit": (5, BYTE), "pf24bit": (6, BYTE), "pf32bit": (7, BYTE), "pfcustom": (8, BYTE),
    "rt_rcdata": (10, WORD), "rt_bitmap": (2, WORD), "rt_icon": (3, WORD), "rt_string": (6, WORD),
    "sm_cxicon": (11, INTEGER), "sm_cyicon": (12, INTEGER), "sm_cxsmicon": (49, INTEGER), "sm_cysmicon": (50, INTEGER),
    "cf_text": (1, WORD), "cf_bitmap": (2, WORD), "cf_metafilepict": (3, WORD), "cf_dib": (8, WORD), "cf_palette": (9, WORD),
    "csacceptscontrols": (0, BYTE), "cscapturemouse": (1, BYTE), "csdesigninteractive": (2, BYTE),
    "csclickevents": (3, BYTE), "csframed": (4, BYTE), "cssetcaption": (5, BYTE), "csopaque": (6, BYTE),
    "csdoubleclicks": (7, BYTE), "csfixedwidth": (8, BYTE), "csfixedheight": (9, BYTE),
    "csnodesignvisible": (10, BYTE), "csreplicatable": (11, BYTE), "csnostdevents": (12, BYTE),
    "csdisplaydragimage": (13, BYTE), "csdesigning": (0, BYTE), "csloading": (1, BYTE),
    "csreading": (2, BYTE), "cswriting": (3, BYTE), "csdestroying": (4, BYTE),
    "error_success": (0, LONGINT), "error_file_not_found": (2, LONGINT),
    "error_insufficient_buffer": (122, LONGINT), "error_already_exists": (183, LONGINT),
    "httransparent": (-1, INTEGER), "htclient": (1, INTEGER), "htcaption": (2, INTEGER),
    "sobeginning": (0, WORD), "socurrent": (1, WORD), "soend": (2, WORD),
    "image_dos_signature": (0x5A4D, WORD), "image_nt_signature": (0x00004550, LONGINT),
    "bs_solid": (0, WORD), "bs_null": (1, WORD), "bs_hollow": (1, WORD), "bs_hatched": (2, WORD), "bs_pattern": (3, WORD),
    "bssolid": (0, BYTE), "bsclear": (1, BYTE), "bsnone": (0, BYTE), "bssingle": (1, BYTE),
    "bssizeable": (2, BYTE), "bsdialog": (3, BYTE), "bstoolwindow": (4, BYTE), "bssizetoolwin": (5, BYTE),
    "fw_dontcare": (0, INTEGER), "fw_normal": (400, INTEGER), "fw_medium": (500, INTEGER),
    "fw_semibold": (600, INTEGER), "fw_bold": (700, INTEGER),
    "mm_text": (1, INTEGER), "mm_lometric": (2, INTEGER), "mm_himetric": (3, INTEGER),
    "mm_loenglish": (4, INTEGER), "mm_hienglish": (5, INTEGER), "mm_twips": (6, INTEGER),
    "mm_isotropic": (7, INTEGER), "mm_anisotropic": (8, INTEGER),
    "cs_vredraw": (1, WORD), "cs_hredraw": (2, WORD), "cs_dblclks": (8, WORD), "cs_owndc": (0x20, WORD),
    "crnone": (-1, INTEGER), "crarrow": (-2, INTEGER), "crcross": (-3, INTEGER),
    "cribeam": (-4, INTEGER), "crhandpoint": (-21, INTEGER), "crappstart": (-19, INTEGER),
    "wheel_delta": (120, INTEGER), "wa_inactive": (0, WORD), "wa_active": (1, WORD), "wa_clickactive": (2, WORD),
    "ws_ex_appwindow": (0x00040000, LONGINT), "ws_ex_toolwindow": (0x00000080, LONGINT),
    "ws_ex_topmost": (0x00000008, LONGINT), "ws_ex_acceptfiles": (0x00000010, LONGINT),
    "mb_okcancel": (1, WORD), "mb_abortretryignore": (2, WORD), "mb_yesnocancel": (3, WORD), "mb_retrycancel": (5, WORD),
    "bif_returnonlyfsdirs": (1, WORD), "bif_newdialogstyle": (0x40, WORD),
    "tpidle": (0, BYTE), "tplowest": (1, BYTE), "tplower": (2, BYTE), "tpnormal": (3, BYTE),
    "tphigher": (4, BYTE), "tphighest": (5, BYTE), "tptimecritical": (6, BYTE),
    "startf_useshowwindow": (1, LONGINT), "startf_usestdhandles": (0x0100, LONGINT),
    "s_ok": (0, LONGINT), "s_false": (1, LONGINT),
    "alnone": (0, BYTE), "altop": (1, BYTE), "albottom": (2, BYTE), "alleft": (3, BYTE), "alright": (4, BYTE), "alclient": (5, BYTE),
    "podesigned": (0, BYTE), "podefault": (1, BYTE), "poscreencenter": (4, BYTE), "podesktopcenter": (5, BYTE),
    "pomainformcenter": (6, BYTE), "poownerformcenter": (7, BYTE),
    "wm_paint": (0x000F, WORD), "wm_size": (0x0005, WORD), "wm_move": (0x0003, WORD),
    "wm_activate": (0x0006, WORD), "wm_setfocus": (0x0007, WORD), "wm_killfocus": (0x0008, WORD),
    "wm_nchittest": (0x0084, WORD), "wm_char": (0x0102, WORD), "wm_sysdeadchar": (0x0107, WORD),
    "wm_timer": (0x0113, WORD), "wm_mousemove": (0x0200, WORD), "wm_lbuttondown": (0x0201, WORD),
    "wm_lbuttonup": (0x0202, WORD), "wm_rbuttondown": (0x0204, WORD), "wm_rbuttonup": (0x0205, WORD),
    "wm_mousewheel": (0x020A, WORD), "wm_dropfiles": (0x0233, WORD),
    "mk_lbutton": (1, WORD), "mk_rbutton": (2, WORD), "mk_shift": (4, WORD), "mk_control": (8, WORD), "mk_mbutton": (16, WORD),
    "gmem_fixed": (0, WORD), "gmem_moveable": (2, WORD), "gmem_zeroinit": (0x40, WORD),
    "default_charset": (1, BYTE), "ansi_charset": (0, BYTE), "out_default_precis": (0, BYTE),
    "clip_default_precis": (0, BYTE), "default_quality": (0, BYTE), "antialiased_quality": (4, BYTE),
    "default_pitch": (0, BYTE), "vrefresh": (116, INTEGER),
    "tmpf_fixed_pitch": (1, BYTE), "tmpf_vector": (2, BYTE), "tmpf_truetype": (4, BYTE), "tmpf_device": (8, BYTE),
    "dcx_window": (0x0001, LONGINT), "dcx_cache": (0x0002, LONGINT), "dcx_noresetattrs": (0x0004, LONGINT),
    "dcx_clipchildren": (0x0008, LONGINT), "dcx_clipsiblings": (0x0010, LONGINT), "dcx_parentclip": (0x0020, LONGINT),
    "dcx_excludergn": (0x0040, LONGINT), "dcx_intersectrgn": (0x0080, LONGINT), "dcx_lockwindowupdate": (0x0400, LONGINT),
    "qs_key": (0x0001, LONGINT), "qs_mousemove": (0x0002, LONGINT), "qs_mousebutton": (0x0004, LONGINT),
    "qs_mouse": (0x0006, LONGINT), "qs_postmessage": (0x0008, LONGINT), "qs_timer": (0x0010, LONGINT),
    "qs_paint": (0x0020, LONGINT), "qs_sendmessage": (0x0040, LONGINT), "qs_hotkey": (0x0080, LONGINT),
    "qs_input": (0x0007, LONGINT), "qs_allevents": (0x00BF, LONGINT), "qs_allinput": (0x00FF, LONGINT),
    "movefile_replace_existing": (1, LONGINT), "movefile_copy_allowed": (2, LONGINT),
    "gwl_style": (-16, INTEGER), "gwl_exstyle": (-20, INTEGER), "gwl_wndproc": (-4, INTEGER), "gwl_userdata": (-21, INTEGER),
    "still_active": (259, LONGINT), "wait_failed": (-1, LONGINT),
    "generic_read": (-2147483648, LONGINT), "generic_write": (0x40000000, LONGINT),
    "file_share_read": (1, LONGINT), "file_share_write": (2, LONGINT), "file_share_delete": (4, LONGINT),
    "create_new": (1, LONGINT), "create_always": (2, LONGINT), "open_existing": (3, LONGINT),
    "open_always": (4, LONGINT), "truncate_existing": (5, LONGINT),
    "file_attribute_normal": (0x80, LONGINT), "file_attribute_directory": (0x10, LONGINT),
    "invalid_handle_value": (-1, LONGINT), "invalid_file_attributes": (-1, LONGINT),
    "monitor_defaulttonull": (0, LONGINT), "monitor_defaulttoprimary": (1, LONGINT), "monitor_defaulttonearest": (2, LONGINT),
    "spi_getworkarea": (48, WORD), "mem_commit": (0x1000, LONGINT), "mem_reserve": (0x2000, LONGINT),
    "mem_release": (0x8000, LONGINT), "page_readwrite": (4, LONGINT),
    "r2_copypen": (13, INTEGER), "r2_xorpen": (7, INTEGER), "r2_not": (6, INTEGER),
    "ps_solid": (0, INTEGER), "ps_dash": (1, INTEGER), "ps_dot": (2, INTEGER), "ps_null": (5, INTEGER),
    "rfreplaceall": (0, BYTE), "rfignorecase": (1, BYTE),
    "schangeiconsize": (61440, WORD), "sinvalidbitmap": (61441, WORD), "sinvalidicon": (61442, WORD),
    "sinvalidmetafile": (61443, WORD), "sicontoclipboard": (61444, WORD), "sinvalidimagesize": (61445, WORD),
    "stoomanyimages": (61446, WORD), "sdimsdonotmatch": (61447, WORD),
    "sunknownclipboardformat": (61448, WORD), "snocanvashandle": (61449, WORD),
    "soutofresources": (61450, WORD), "sunknownextension": (61451, WORD),
    "svmetafiles": (61452, WORD), "svicons": (61453, WORD), "svbitmaps": (61454, WORD),
    "file_attribute_readonly": (0x01, LONGINT), "file_attribute_temporary": (0x100, LONGINT),
    "halftone": (4, INTEGER), "so_error": (0x1007, WORD), "so_rcvtimeo": (0x1006, WORD),
    "tcp_nodelay": (1, WORD), "offilemustexist": (0x1000, WORD), "ofoverwriteprompt": (2, WORD),
    "planes": (14, INTEGER), "bitspixel": (12, INTEGER), "logpixelsx": (88, INTEGER), "logpixelsy": (90, INTEGER),
    "wm_mousefirst": (0x0200, WORD), "wm_contextmenu": (0x007B, WORD),
    "eto_opaque": (2, WORD), "eto_clipped": (4, WORD), "tme_leave": (2, LONGINT),
    "wsaeaddrinuse": (10048, INTEGER), "wsaeconnreset": (10054, INTEGER),
    "sw_minimize": (6, INTEGER), "create_default_error_mode": (0x04000000, LONGINT),
    "dupignore": (0, BYTE), "dupaccept": (1, BYTE), "duperror": (2, BYTE),
    "bisystemmenu": (0, BYTE), "biminimize": (1, BYTE), "bimaximize": (2, BYTE), "bihelp": (3, BYTE),
    "out_tt_only_precis": (7, BYTE), "fsbold": (0, BYTE), "fsitalic": (1, BYTE),
    "fsunderline": (2, BYTE), "fsstrikeout": (3, BYTE), "bvnone": (0, BYTE), "bvlowered": (1, BYTE),
    "bvraised": (2, BYTE), "bmdib": (0, BYTE), "bmddb": (1, BYTE),
    "gwl_hwndparent": (-8, INTEGER), "page_execute_readwrite": (0x40, LONGINT),
    "ws_overlapped": (0, LONGINT), "ws_popup": (-2147483648, LONGINT), "ws_child": (0x40000000, LONGINT),
    "ws_visible": (0x10000000, LONGINT), "ws_disabled": (0x08000000, LONGINT),
    "ws_clipsiblings": (0x04000000, LONGINT), "ws_clipchildren": (0x02000000, LONGINT),
    "ws_caption": (0x00C00000, LONGINT), "ws_border": (0x00800000, LONGINT), "ws_dlgframe": (0x00400000, LONGINT),
    "ws_sysmenu": (0x00080000, LONGINT), "ws_thickframe": (0x00040000, LONGINT),
    "ws_minimizebox": (0x00020000, LONGINT), "ws_maximizebox": (0x00010000, LONGINT),
    "ws_overlappedwindow": (0x00CF0000, LONGINT),
    "handle_flag_inherit": (1, LONGINT), "drive_removable": (2, WORD), "drive_fixed": (3, WORD),
    "drive_remote": (4, WORD), "drive_cdrom": (5, WORD), "whiteness": (0x00FF0062, LONGINT),
    "lang_german": (0x07, WORD), "lang_english": (0x09, WORD),
    "image_directory_entry_import": (1, WORD), "image_directory_entry_resource": (2, WORD),
    "ofhideradonly": (4, WORD), "ofhidereadonly": (4, WORD), "ofpathmustexist": (0x0800, WORD),
    "wm_mouselast": (0x0209, WORD), "internet_option_connect_timeout": (2, LONGINT),
    "internet_option_send_timeout": (5, LONGINT), "internet_option_receive_timeout": (6, LONGINT),
    "ta_left": (0, WORD), "ta_right": (2, WORD), "ta_center": (6, WORD),
    "ta_top": (0, WORD), "ta_bottom": (8, WORD), "ta_baseline": (24, WORD),
    "jsfullsize": (0, BYTE), "jshalf": (1, BYTE), "jsquarter": (2, BYTE), "jseighth": (3, BYTE),
    "wsaeacces": (10013, INTEGER), "wsaemsgsize": (10040, INTEGER), "wsaeconnrefused": (10061, INTEGER),
    "cp_acp": (0, WORD), "cp_utf8": (65001, WORD),
    "create_no_window": (0x08000000, LONGINT), "create_suspended": (0x00000004, LONGINT),
    "ff_dontcare": (0, BYTE), "ff_swiss": (0x20, BYTE), "clbtnface": (-2147483633, LONGINT),
    "std_input_handle": (-10, LONGINT), "std_output_handle": (-11, LONGINT), "std_error_handle": (-12, LONGINT),
    "cbm_init": (4, LONGINT), "error_access_denied": (5, LONGINT), "error_bad_exe_format": (193, LONGINT),
    "ofnochangedir": (8, WORD), "white_brush": (0, INTEGER), "black_brush": (4, INTEGER),
    "null_brush": (5, INTEGER), "hollow_brush": (5, INTEGER), "white_pen": (6, INTEGER),
    "black_pen": (7, INTEGER), "null_pen": (8, INTEGER),
    "wsaetimedout": (10060, INTEGER), "sem_failcriticalerrors": (1, WORD), "sem_noopenfileerrorbox": (0x8000, WORD),
    "pm_noremove": (0, WORD), "pm_remove": (1, WORD),
    "taleftjustify": (0, BYTE), "tarightjustify": (1, BYTE), "tacenter": (2, BYTE),
    "fd_read": (1, LONGINT), "fd_write": (2, LONGINT), "fd_accept": (8, LONGINT),
    "fd_connect": (16, LONGINT), "fd_close": (32, LONGINT),
    "movefile_write_through": (8, LONGINT), "ta_noupdatecp": (0, WORD), "ta_updatecp": (1, WORD),
    "wm_keyfirst": (0x0100, WORD), "wm_keylast": (0x0108, WORD),
    "error_sharing_violation": (32, LONGINT), "system_font": (13, INTEGER),
    "sd_receive": (0, INTEGER), "sd_send": (1, INTEGER), "sd_both": (2, INTEGER),
    "wsaenetunreach": (10051, INTEGER), "wsaehostunreach": (10065, INTEGER),
    "lbstandard": (0, BYTE), "lbownerdrawfixed": (1, BYTE), "lbownerdrawvariable": (2, BYTE),
    "tltop": (0, BYTE), "tlcenter": (1, BYTE), "tlbottom": (2, BYTE),
    "mb_iconquestion": (0x20, WORD),
    "idi_application": (32512, WORD), "idi_hand": (32513, WORD), "idi_question": (32514, WORD),
    "idi_exclamation": (32515, WORD), "idi_asterisk": (32516, WORD),
    # Classic Turbo Pascal Dos/Graph/Crt constants
    "anyfile": (0x3F, WORD), "readonly": (0x01, WORD), "hidden": (0x02, WORD),
    "sysfile": (0x04, WORD), "volumeid": (0x08, WORD), "directory": (0x10, WORD), "archive": (0x20, WORD),
    "detect": (0, INTEGER), "grok": (0, INTEGER), "solidfill": (1, WORD), "emptyfill": (0, WORD),
    "solidln": (0, WORD), "dottedln": (1, WORD), "centerln": (2, WORD), "dashedln": (3, WORD),
    "normwidth": (1, WORD), "thickwidth": (3, WORD), "defaultfont": (0, WORD), "horizdir": (0, WORD),
    "vertdir": (1, WORD), "copyput": (0, WORD), "xorput": (1, WORD), "orput": (2, WORD), "andput": (3, WORD),
    "black": (0, BYTE), "blue": (1, BYTE), "green": (2, BYTE), "cyan": (3, BYTE),
    "red": (4, BYTE), "magenta": (5, BYTE), "brown": (6, BYTE), "lightgray": (7, BYTE),
    "darkgray": (8, BYTE), "lightblue": (9, BYTE), "lightgreen": (10, BYTE), "lightcyan": (11, BYTE),
    "lightred": (12, BYTE), "lightmagenta": (13, BYTE), "yellow": (14, BYTE), "white": (15, BYTE),
    "blink": (128, BYTE), "co80": (3, WORD), "bw80": (2, WORD), "lastmode": (255, WORD),
    "vgahi": (2, INTEGER), "vgamed": (1, INTEGER), "vgalo": (0, INTEGER), "egahi": (1, INTEGER),
    "cgac0": (0, INTEGER), "cgac1": (1, INTEGER), "cgac2": (2, INTEGER), "cgac3": (3, INTEGER),
    "evnothing": (0, WORD), "evmousedown": (1, WORD), "evmouseup": (2, WORD), "evmousemove": (4, WORD),
    "evmouseauto": (8, WORD), "evkeydown": (0x10, WORD), "evcommand": (0x100, WORD), "evbroadcast": (0x200, WORD),
    "cmvalid": (0, WORD), "cmquit": (1, WORD), "cmerror": (2, WORD), "cmmenu": (3, WORD),
    "cmclose": (4, WORD), "cmzoom": (5, WORD), "cmresize": (6, WORD), "cmnext": (7, WORD),
    "cmprev": (8, WORD), "cmhelp": (9, WORD), "cmok": (10, WORD), "cmcancel": (11, WORD),
    "cmyes": (12, WORD), "cmno": (13, WORD), "cmdefault": (14, WORD),
    "kbesc": (0x011B, WORD), "kbenter": (0x1C0D, WORD), "kbtab": (0x0F09, WORD),
    "kbup": (0x4800, WORD), "kbdown": (0x5000, WORD), "kbleft": (0x4B00, WORD), "kbright": (0x4D00, WORD),
    "true": (1, BOOLEAN), "false": (0, BOOLEAN),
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
        search_paths: Sequence[Path] = (),
        exclude: Collection[str] = (),
        include_program: bool = False,
    ) -> None:
        """Load units from `directory` and optional `search_paths` (`exclude` skips unit stems; `include_program` adds the `.DPR` unit)."""
        self.oracle = oracle
        self.external_sizes = {k.lower(): v for k, v in (external_sizes or {}).items()}
        self.units: dict[str, Unit] = {}
        self.program_unit: Unit | None = None
        self.pending: list = []  # (pointer type, unit, target node, scope): resolved after a section
        self.classes: list = []  # (class type, unit, scope): laid out after all units are declared
        self.laid: set[int] = set()  # ids of the classes laid out; self.classes keeps them alive
        self.laid_classes = 0  # leading entries of self.classes laid out
        self._forward_classes: set[int] = set()
        self._in_interface: set[str] = set()
        excluded = {name.lower() for name in exclude}
        files: dict[str, Path] = {}
        for folder in (directory, *search_paths):
            for pat in ("*.PAS", "*.pas"):
                for path in sorted(folder.glob(pat)):
                    stem = path.stem.lower()
                    if stem not in excluded and stem not in files:
                        files[stem] = path
        dpr: Path | None = None
        if entry_dpr is not None:
            candidate = Path(entry_dpr)
            candidate = candidate if candidate.is_absolute() else directory / candidate
            if candidate.is_file():
                dpr = candidate
        else:
            dprs = sorted({p.resolve(): p for pat in ("*.DPR", "*.dpr") for p in directory.glob(pat)}.values())
            if len(dprs) == 1:
                dpr = dprs[0]
            else:
                dpr = next((p for p in dprs if p.name.lower() == "holiday.dpr"), None)
        if dpr is not None:
            prog_u = parse(dpr.read_bytes().decode("latin-1"), defines, dpr.parent)
            self.program_unit = prog_u
            todo = [u.lower() for u in prog_u.uses]
            if include_program:
                self.units[prog_u.name.lower()] = prog_u
        else:  # a test directory: every unit
            todo = list(files)
        while todo:
            name = todo.pop()
            if name in self.units or name not in files:
                continue
            unit = parse(files[name].read_bytes().decode("latin-1"), defines, files[name].parent)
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
            self._in_interface.add(name)
            try:
                self.declare(name, self.units[name].interface, self.public[name], self.scopes[name])
            finally:
                self._in_interface.discard(name)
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
        visiting: set[str] = set()
        def visit(name: str) -> None:
            if name in order or name in visiting or name not in self.units:
                return
            visiting.add(name)
            for used in self.units[name].interface_uses:
                visit(used.lower())
            visiting.discard(name)
            if name not in order:
                order.append(name)
        for name in self.units:
            visit(name)
        return order

    # ---- declarations
    def declare(self, unit: str, decls: list, public: dict | None, scope: dict, local: bool = False) -> None:
        local_syms: set[str] = set()
        for d in decls:
            entries: list[Symbol] = []
            if isinstance(d, (Routine, Header)):
                header = d.header if isinstance(d, Routine) else d
                if "." in header.name:
                    continue  # a method body: reached through its class
                key = header.name.lower()
                if key in scope and scope[key].kind == "routine" and isinstance(d, Routine) \
                        and (not local or key in local_syms):
                    prev = scope[key].value
                    if isinstance(prev, Header):
                        if not d.header.params and prev.params:
                            d.header.params = prev.params
                        if d.header.result is None and prev.result is not None:
                            d.header.result = prev.result
                        old_defs = [p.default for p in prev.params for _ in p.names]
                        new_flat = [(p, n) for p in d.header.params for n in p.names]
                        if len(old_defs) == len(new_flat) and any(x is not None for x in old_defs):
                            d.header.params = [
                                Param([n], p.type, p.mode, p.default if p.default is not None else dflt)
                                for (p, n), dflt in zip(new_flat, old_defs)
                            ]
                    scope[key].value = d  # the body of an interface or forward header
                    continue
                entries.append(Symbol("routine", header.name, unit, value=d))
            elif d[0] == "const":
                entries.append(Symbol("const" if d[2] is None else "var", d[1], unit,
                                      type=self.type_of(unit, d[2], scope, public=public) if d[2] is not None else None,
                                      value=d[3]))
            elif d[0] == "type":
                existing = scope.get(d[1].lower())
                if not local and isinstance(d[2], tuple) and d[2][0] == "class" and existing is not None \
                        and existing.kind == "type" and existing.type is not None \
                        and id(existing.type) in self._forward_classes:
                    # Complete a forward class declaration in place so earlier references see its fields/methods.
                    t = existing.type
                    self._forward_classes.discard(id(t))
                    t.size = 0 if d[2][3] == "object" else 4
                    t.is_object = d[2][3] == "object"
                    t.parent = self.named(unit, d[2][1], scope) if d[2][1] else None
                    t.members = d[2][2]
                    self.classes.append((t, unit, scope))
                    if t.is_object:
                        self._lay_class(t, unit, scope, {id(c): (u, s) for c, u, s in self.classes})
                else:
                    t = self.type_of(unit, d[2], scope, d[1], public=public)
                entries.append(Symbol("type", d[1], unit, type=t))
            elif d[0] == "var":
                t = self.type_of(unit, d[2], scope, public=public)
                for n in d[1]:
                    entries.append(Symbol("var", n, unit, type=t, absolute=d[3], value=d[4]))
            for s in entries:
                k = s.name.lower()
                scope[k] = s
                if local:
                    local_syms.add(k)
                if public is not None:
                    public[k] = s

    def type_of(self, unit: str, node: Any, scope: dict, name: str = "", public: dict | None = None) -> Type:
        try:
            return self.build_type(unit, node, scope, name, public=public)
        except ValueError as e:  # an external constant in a bound: unknown until the oracle reads it
            return Type("unknown", 0, name=name or str(e))

    def build_type(self, unit: str, node: Any, scope: dict, name: str = "", public: dict | None = None) -> Type:
        kind = node[0]
        if kind == "name":
            return self.named(unit, node[1], scope)
        if kind == "pointer":
            target = node[1]
            t = Type("pointer", 4, name=name)
            self.pending.append((t, unit, target, scope))  # targets may be declared later in the section
            return t
        if kind == "array":
            elem = self.type_of(unit, node[2], scope, public=public)
            if elem.is_object and id(elem) not in self.laid:
                self._lay_if_registered(elem)
            if not node[1]:  # Delphi dynamic array (`array of T`)
                return Type("array", 4, target=elem, name=name, lo=0, hi=-1)
            t = elem
            for dim in reversed(node[1]):
                lo, hi = self.bounds(unit, dim, scope)
                t = Type("array", (hi - lo + 1) * t.size, target=t, lo=lo, hi=hi)
            t.name = name
            return t
        if kind == "record":
            t = Type("record", 0, name=name)
            t.size = self.layout(unit, node[1], scope, t.fields, 0, packed=node[2], public=public)
            return t
        if kind == "class":
            t = Type("class", 0 if node[3] == "object" else 4, name=name, is_object=node[3] == "object")
            t.parent = self.named(unit, node[1], scope) if node[1] else None
            t.members = node[2]
            self.classes.append((t, unit, scope))
            if t.is_object:
                self._lay_class(t, unit, scope, {id(c): (u, s) for c, u, s in self.classes})
            return t
        if kind == "forward_class":
            t = Type("class", 4, name=name)
            self._forward_classes.add(id(t))
            return t
        if kind == "classref":
            return Type("classref", 4, name=name)
        if kind == "set":
            lo, hi = self.bounds(unit, node[1], scope)
            return Type("set", (hi // 8) - (lo // 8) + 1, name=name, lo=lo, hi=hi)
        if kind == "string":
            n = self.const_int(unit, node[1], scope)
            return Type("string", n + 1, hi=n, name=name)
        if kind == "enum":
            t = Type("enum", 1 if len(node[1]) <= 256 else 2, name=name, hi=len(node[1]) - 1)
            for i, member in enumerate(node[1]):
                sym = Symbol("const", member, unit, type=t, value=("num", i))
                scope[member.lower()] = sym
                if public is not None:
                    public[member.lower()] = sym
            return t
        if kind == "range":
            lo, hi = self.const_int(unit, node[1], scope), self.const_int(unit, node[2], scope)
            size = (
                1 if (0 <= lo and hi <= 255) or (-128 <= lo and hi <= 127)
                else 2 if (0 <= lo and hi <= 65535) or (-32768 <= lo and hi <= 32767)
                else 4
            )
            return Type("int", size, signed=lo < 0, name=name, lo=lo, hi=hi, is_subrange=True)
        if kind == "proc":
            return Type("proc", 8 if node[2] else 4, name=name, header=node[1], of_object=node[2])
        if kind == "file":
            return Type("file", 128, name=name)
        if kind == "open":
            return Type("array", 0, target=self.type_of(unit, node[1], scope, public=public), name=name, lo=0, hi=-1)
        raise ValueError(f"type node {kind}")

    def _lay_if_registered(self, t: Type) -> None:
        owners = {id(c): (u, s) for c, u, s in self.classes}
        if id(t) in owners:
            self._lay_class(t, *owners[id(t)], owners)

    def _lay_class(self, t: Type, unit: str, scope: dict, owners: dict[int, tuple[str, dict]]) -> None:
        if id(t) in self.laid:
            return
        self.laid.add(id(t))
        base = 0
        if t.parent is not None:
            if t.parent.kind == "class" and id(t.parent) in owners:
                self._lay_class(t.parent, *owners[id(t.parent)], owners)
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

    def resolve_pending(self) -> None:
        while self.pending:
            t, unit, target, scope = self.pending.pop()
            t.target = self.type_of(unit, target, scope)
        owners = {id(c): (u, s) for c, u, s in self.classes}
        for t, unit, scope in self.classes[self.laid_classes:]:
            self._lay_class(t, unit, scope, owners)
        self.laid_classes = len(self.classes)
        while self.pending:
            t, unit, target, scope = self.pending.pop()
            t.target = self.type_of(unit, target, scope)

    def _layout_part(
        self, unit: str, field_list: list, scope: dict, out: dict, offset: int, packed: bool, public: dict | None,
    ) -> tuple[int, int]:
        place = (lambda o, t: o) if packed else align
        widest = 0
        for entry in field_list:
            if entry[0] == "variant":
                _, tag, tag_type, arms = entry
                if tag:
                    t = self.type_of(unit, tag_type, scope, public=public)
                    offset = place(offset, t)
                    out[tag.lower()] = (offset, t)
                    offset += t.size
                    widest = max(widest, t.size)
                start, end = offset, offset
                for arm in arms:
                    arm_end, arm_wide = self._layout_part(unit, arm, scope, out, start, packed, public)
                    end = max(end, arm_end)
                    widest = max(widest, arm_wide)
                offset = end
                continue
            names, node = entry
            t = self.type_of(unit, node, scope, public=public)
            if t.is_object and id(t) not in self.laid:
                self._lay_if_registered(t)
            for n in names:
                offset = place(offset, t)
                out[n.lower()] = (offset, t)
                offset += t.size
                widest = max(widest, t.size)
        return offset, widest

    def layout(
        self, unit: str, field_list: list, scope: dict, out: dict, offset: int, packed: bool = False,
        public: dict | None = None,
    ) -> int:
        """Lay field_list out from offset into out; the end offset. A packed record has no alignment."""
        end, widest = self._layout_part(unit, field_list, scope, out, offset, packed, public)
        return end + (end & 1) if widest >= 2 and not packed else end

    def bounds(self, unit: str, node: Any, scope: dict) -> tuple[int, int]:
        if node[0] == "range":
            return self.const_int(unit, node[1], scope), self.const_int(unit, node[2], scope)
        t = self.type_of(unit, node, scope)
        if t.kind == "enum" or (t.kind == "int" and t.is_subrange):
            return t.lo, t.hi
        if t.kind in ("bool", "char") or t.kind == "int" and t.size == 1:
            return (0, 1) if t.kind == "bool" else (-128, 127) if t.signed else (0, 255)
        raise ValueError(f"no bounds for {node}")

    def named(self, unit: str, dotted: str, scope: dict) -> Type:
        key = dotted.lower().rpartition(".")[2]
        if "." in dotted:
            prefix = dotted.lower().partition(".")[0]
            if prefix == unit:
                s = self.scopes[unit].get(key)
            elif prefix in self.public:
                s = self.public[prefix].get(key)
            else:
                if prefix in ("wintypes", "windows") and key == "tbitmap":
                    ext_key = f"{prefix}.{key}"
                    if ext_key not in self.externals:
                        self.externals[ext_key] = Type("external", EXTERNAL_CLASS_SIZE, name="WinTypes_TBitmap")
                    return self.externals[ext_key]
                if key in BUILTINS:
                    return BUILTINS[key]
                if key not in self.externals:
                    self.externals[key] = Type("external", EXTERNAL_CLASS_SIZE, name=dotted.rpartition(".")[2])
                return self.externals[key]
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
        if unit in self._in_interface:
            for name in reversed(self.units[unit].interface_uses):
                s = self.public.get(name.lower(), {}).get(key)
                if s is not None:
                    return s
            return None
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

    def _lookup_qualified(self, unit: str, prefix: str, member: str) -> Symbol | None:
        ukey, mkey = prefix.lower(), member.lower()
        if ukey == unit:
            return self.scopes[unit].get(mkey)
        if ukey in self.public:
            return self.public[ukey].get(mkey)
        return None

    def _fold(self, unit: str, node: Any, scope: dict, seen: frozenset[int]) -> tuple[str, Any] | None:
        """Fold a constant expression to `(tag, value)` where tag is `int|bool|char|str|float`, or None."""
        kind = node[0]
        if kind == "num":
            return ("float" if isinstance(node[1], float) else "int"), node[1]
        if kind == "str":
            return ("char" if len(node[1]) == 1 else "str"), node[1]
        if kind == "field" and node[1][0] == "name":
            s = self._lookup_qualified(unit, node[1][1], node[2])
            if s is not None and s.kind == "const" and id(s) not in seen:
                return self._fold(s.unit, s.value, self.scopes[s.unit], seen | {id(s)})
            return None
        if kind == "name":
            key = node[1].lower()
            s = scope.get(key) or self.find_public(unit, key)
            if s is not None and s.kind == "const":
                if id(s) in seen:
                    return None
                next_scope = scope if (s.unit == unit and key in scope) else self.scopes[s.unit]
                res = self._fold(s.unit, s.value, next_scope, seen | {id(s)})
                if res is not None and s.type is not None and s.type.kind == "bool" and res[0] == "int":
                    return ("bool", int(bool(res[1])))
                return res
            if key in BUILTIN_CONSTS:
                val, typ = BUILTIN_CONSTS[key]
                return ("bool" if typ.kind == "bool" else "int"), val
            if key in ("true", "false"):
                return ("bool", 1 if key == "true" else 0)
            if key in ("maxint", "maxlongint"):
                return ("int", 32767 if key == "maxint" else 2147483647)
            return None
        if kind == "un":
            sub = self._fold(unit, node[2], scope, seen)
            if sub is None:
                return None
            stag, sv = sub
            if node[1] == "-":
                if stag == "float":
                    return ("float", -sv)
                if stag == "int":
                    return ("int", -sv)
                return None
            if stag == "bool":
                return ("bool", int(not sv))
            if stag == "int":
                return ("int", ~sv)
            return None
        if kind == "bin":
            la = self._fold(unit, node[2], scope, seen)
            lb = self._fold(unit, node[3], scope, seen)
            if la is None or lb is None:
                return None
            atag, av = la
            btag, bv = lb
            op = node[1]
            if op == "+" and atag in ("str", "char") and btag in ("str", "char"):
                return ("str", av + bv)
            if atag == "char":
                atag, av = "int", ord(av)
            if btag == "char":
                btag, bv = "int", ord(bv)
            if atag in ("int", "float") and btag in ("int", "float") and (atag == "float" or btag == "float" or op == "/"):
                if op == "/":
                    return ("float", av / bv) if bv else None
                if op == "+":
                    return ("float", av + bv)
                if op == "-":
                    return ("float", av - bv)
                if op == "*":
                    return ("float", av * bv)
                return None
            if atag not in ("int", "bool") or btag not in ("int", "bool"):
                return None
            if op == "+":
                return ("int", av + bv)
            if op == "-":
                return ("int", av - bv)
            if op == "*":
                return ("int", av * bv)
            if op == "div":
                if not bv:
                    return None
                q = (abs(av) // abs(bv)) * (-1 if (av < 0) ^ (bv < 0) else 1)
                return ("int", q)
            if op == "mod":
                if not bv:
                    return None
                q = (abs(av) // abs(bv)) * (-1 if (av < 0) ^ (bv < 0) else 1)
                return ("int", av - q * bv)
            if op == "and":
                return ("bool" if atag == "bool" and btag == "bool" else "int", av & bv)
            if op == "or":
                return ("bool" if atag == "bool" and btag == "bool" else "int", av | bv)
            if op == "xor":
                return ("bool" if atag == "bool" and btag == "bool" else "int", av ^ bv)
            if op == "shl":
                return ("int", av << bv) if 0 <= bv <= 64 else None
            if op == "shr":
                if not 0 <= bv <= 64:
                    return None
                u = (av & 0xFFFFFFFF) if -0x80000000 <= av < 0 else (av & 0xFFFFFFFFFFFFFFFF) if av < 0 else av
                return ("int", u >> bv)
            if op == "=":
                return ("bool", int(av == bv))
            if op == "<>":
                return ("bool", int(av != bv))
            if op == "<":
                return ("bool", int(av < bv))
            if op == ">":
                return ("bool", int(av > bv))
            if op == "<=":
                return ("bool", int(av <= bv))
            if op == ">=":
                return ("bool", int(av >= bv))
            return None
        if kind == "call" and node[1][0] == "name" and len(node[2]) == 1:
            fn = node[1][1].lower()
            if fn in ("lo", "hi", "abs", "succ", "pred", "swap"):
                sub = self._fold(unit, node[2][0], scope, seen)
                if sub is not None and sub[0] in ("int", "bool", "char"):
                    v = ord(sub[1]) if sub[0] == "char" else sub[1]
                    if fn == "lo":
                        return ("int", v & 0xFF)
                    if fn == "hi":
                        return ("int", (v >> 8) & 0xFF)
                    if fn == "abs":
                        return ("int", abs(v))
                    if fn == "succ":
                        return ("int", v + 1)
                    if fn == "pred":
                        return ("int", v - 1)
                    return ("int", ((v >> 8) & 0xFF) | ((v & 0xFF) << 8))
            if fn in ("chr", "char", "ansichar"):
                sub = self._fold(unit, node[2][0], scope, seen)
                if sub is not None and sub[0] in ("int", "bool", "char"):
                    v = ord(sub[1]) if sub[0] == "char" else sub[1]
                    return ("char", chr(v & 0xFF))
            if fn == "ord":
                sub = self._fold(unit, node[2][0], scope, seen)
                if sub is not None and sub[0] in ("int", "bool", "char"):
                    return ("int", ord(sub[1]) if sub[0] == "char" else sub[1])
            if fn == "boolean":
                sub = self._fold(unit, node[2][0], scope, seen)
                if sub is not None and sub[0] in ("int", "bool", "char"):
                    v = ord(sub[1]) if sub[0] == "char" else sub[1]
                    return ("bool", int(bool(v)))
            cast_type: Type | None = None
            if fn in BUILTINS and BUILTINS[fn].kind in ("int", "bool", "char", "enum"):
                cast_type = BUILTINS[fn]
            else:
                sym = scope.get(fn) or self.find_public(unit, fn)
                if sym is not None and sym.kind == "type" and sym.type is not None \
                        and sym.type.kind in ("int", "bool", "char", "enum"):
                    cast_type = sym.type
            if cast_type is not None:
                sub = self._fold(unit, node[2][0], scope, seen)
                if sub is not None and sub[0] in ("int", "bool", "char"):
                    v = ord(sub[1]) if sub[0] == "char" else sub[1]
                    if cast_type.kind == "int" and cast_type.size in (1, 2, 4):
                        bits = cast_type.size * 8
                        v &= (1 << bits) - 1
                        if cast_type.signed and v >= (1 << (bits - 1)):
                            v -= 1 << bits
                    return ("bool" if cast_type.kind == "bool" else "int"), v
            if fn == "sizeof":
                arg = node[2][0]
                if arg[0] == "name":
                    key = arg[1].lower()
                    s = scope.get(key) or self.find_public(unit, key)
                    if s is not None:
                        if s.type is not None and s.type.is_object and id(s.type) not in self.laid:
                            self._lay_if_registered(s.type)
                        return ("int", s.type.size) if s.type is not None and s.type.size > 0 else None
                    bt = BUILTINS.get(key)
                    return ("int", bt.size) if bt is not None and bt.size > 0 else None
                if arg[0] == "field" and arg[1][0] == "name":
                    s = self._lookup_qualified(unit, arg[1][1], arg[2])
                    if s is not None and s.type is not None and s.type.size > 0:
                        return ("int", s.type.size)
            if fn in ("low", "high"):
                arg = node[2][0]
                t = None
                if arg[0] == "name":
                    key = arg[1].lower()
                    s = scope.get(key) or self.find_public(unit, key)
                    t = s.type if s is not None and s.type is not None else BUILTINS.get(key)
                elif arg[0] == "field" and arg[1][0] == "name":
                    s = self._lookup_qualified(unit, arg[1][1], arg[2])
                    t = s.type if s is not None else None
                if t is not None:
                    b = type_bounds(t)
                    if b is not None:
                        return ("int", b[0] if fn == "low" else b[1])
        return None

    def fold(self, unit: str, node: Any, scope: dict) -> Any:
        """A constant expression's value (int, float, or str), or None."""
        res = self._fold(unit, node, scope, frozenset())
        if res is None:
            return None
        tag, val = res
        return ord(val) if tag == "char" else val


def type_bounds(t: Type) -> tuple[int, int] | None:
    """Return `(lo, hi)` for ordinal, fixed array, or string types, or `None` when unbounded."""
    if t.kind == "enum":
        return t.lo, t.hi
    if t.kind == "bool":
        return 0, 1
    if t.kind == "char":
        return 0, 255
    if t.kind == "int":
        if t.is_subrange or t.hi != 0 or t.lo != 0:
            return t.lo, t.hi
        return {
            (1, False): (0, 255), (1, True): (-128, 127),
            (2, False): (0, 65535), (2, True): (-32768, 32767),
            (4, False): (0, 0xFFFFFFFF), (4, True): (-2147483648, 2147483647),
        }.get((t.size, t.signed))
    if t.kind == "array" and t.hi >= t.lo:
        return t.lo, t.hi
    if t.kind == "string":
        return 0, t.hi
    return None


def routine_scope(program: Program, unit: str, routine: Routine) -> dict[str, Symbol]:
    """The names visible inside routine: the unit scope plus params, locals and (for a method) Self."""
    scope = dict(program.scopes[unit])
    header = routine.header
    if "." in header.name:
        cls_name, _, mname = header.name.rpartition(".")
        cls = program.named(unit, cls_name, scope)
        scope["self"] = Symbol("param", "Self", unit, type=cls)
        if cls.kind == "class" and mname.lower() in cls.methods:
            decl_hdr, _ = cls.methods[mname.lower()]
            if not header.params and decl_hdr.params:
                header.params = decl_hdr.params
            if header.result is None and decl_hdr.result is not None:
                header.result = decl_hdr.result
    for p in header.params:
        t = program.type_of(unit, p.type, scope) if p.type is not None else UNTYPED
        for n in p.names:
            scope[n.lower()] = Symbol("param", n, unit, type=t, mode=p.mode)
    if header.result is not None:
        scope["result"] = Symbol("local", "Result", unit, type=program.type_of(unit, header.result, scope))
    program.declare(unit, routine.decls, None, scope, local=True)
    program.resolve_pending()
    return scope
