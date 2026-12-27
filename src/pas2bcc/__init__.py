"""Byte-identical Pascal to Borland C++ converter and OMF lowering pipeline."""

from pas2bcc.config import ProjectConfig, find_root, load_config
from pas2bcc.ne import (
    NeFixup,
    NeImage,
    NeParseError,
    NeRawFixup,
    NeSegment,
    load_ne_image,
    logical_segment_bytes,
    read_segment_fixups,
    walk_fixup_chain,
)
from pas2bcc.omf import fixup_targets, listing, mask, mask_far_calls, read_omf
from pas2bcc.pascal import ParseError, Routine, Unit, lex, parse, routines
from pas2bcc.sema import Program, Symbol, Type
from pas2bcc.sources import c_sources, unit_of
from pas2bcc.translate import Output, Translator, Unsupported

__version__ = "0.11.0"

__all__ = [
    "NeFixup",
    "NeImage",
    "NeParseError",
    "NeRawFixup",
    "NeSegment",
    "Output",
    "ParseError",
    "Program",
    "ProjectConfig",
    "Routine",
    "Symbol",
    "Translator",
    "Type",
    "Unit",
    "Unsupported",
    "__version__",
    "c_sources",
    "find_root",
    "fixup_targets",
    "lex",
    "listing",
    "load_config",
    "load_ne_image",
    "logical_segment_bytes",
    "mask",
    "mask_far_calls",
    "parse",
    "read_omf",
    "read_segment_fixups",
    "routines",
    "unit_of",
    "walk_fixup_chain",
]
