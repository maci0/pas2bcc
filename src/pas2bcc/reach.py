"""Widen forward short jumps in `wasm` output to match Delphi's reach limits.

Delphi checks reach at long size: conditional (5B) stays short <= `JCC_REACH`, `jmp` (3B) <= `JMP_REACH`
(`wasm` uses 127). Backward jumps use full range in both.
"""

import re

import capstone

JCC_REACH, JMP_REACH = 124, 126
INVERSE = {"je": "jne", "jne": "je", "jl": "jge", "jge": "jl", "jg": "jle", "jle": "jg",
           "jb": "jae", "jae": "jb", "ja": "jbe", "jbe": "ja",
           "js": "jns", "jns": "js", "jo": "jno", "jno": "jo", "jp": "jnp", "jnp": "jp"}
_REGS = frozenset({"ax", "bx", "cx", "dx", "si", "di", "sp", "bp"})
JUMP = re.compile(r"^\t(j\w+)\t(?:short |near ptr )?(@?[\w@]+)$")


def _jumps(code: bytes) -> list[capstone.CsInsn]:
    md = capstone.Cs(capstone.CS_ARCH_X86, capstone.CS_MODE_16)
    return [i for i in md.disasm(code, 0) if i.mnemonic in INVERSE or i.mnemonic == "jmp" and re.fullmatch(r"(0x)?[0-9a-f]+", i.op_str)]


def widen(asm: str, routines: dict[str, bytes]) -> str | None:
    """Return `asm` with over-reach short forward jumps widened (by `routines` code map), or None if unchanged."""
    out: list[str] = []
    changed, labels = 0, asm.count("\n@over@")  # those of an earlier round
    jumps: list[capstone.CsInsn] = []
    for line in asm.splitlines():
        if m := re.match(r"([\w@]+)\tproc\b", line):
            jumps = _jumps(routines.get(m.group(1), b""))
        m = JUMP.match(line)
        if m and jumps and (m.group(1) in INVERSE or m.group(1) == "jmp") and m.group(2).lower() not in _REGS:
            op, target = m.groups()
            at = jumps.pop(0)
            if at.mnemonic == INVERSE.get(op):  # wasm wrote `j!cc over; jmp target`
                if jumps:
                    jumps.pop(0)
            elif at.mnemonic != op:
                raise ValueError(f"{line!r} was assembled as {at.mnemonic} {at.op_str}")
            else:
                distance = int(at.op_str, 16) - at.address - at.size
                if at.size == 2 and distance > (JMP_REACH if op == "jmp" else JCC_REACH):
                    changed += 1
                    if op == "jmp":
                        line = f"\tjmp\tnear ptr {target}"
                    else:
                        over = f"@over@{labels + changed}"
                        out += [f"\t{INVERSE[op]}\tshort {over}", f"\tjmp\tnear ptr {target}"]
                        line = f"{over}:"
        out.append(line)
    return "\n".join(out) + "\n" if changed else None
