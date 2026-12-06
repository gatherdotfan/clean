#!/usr/bin/env python3
"""Prints the machine code of functions in an x86-64 ELF object as C arrays, for gen.c.

  python3 leanc/code/field6.py > field6.s
  clang -target x86_64-linux-gnu -c field6.s -o field6.o
  python3 leanc/code/blob.py field6.o mul_mont6 add_mod6 sub_mod6

`make check-field6` does this (and `make check-fe25519`, for leanc/code/fe25519.py), and requires the arrays to be gen.c's, byte for byte (CI runs it).

Each function must be whole in itself: the object may have no relocations against its code (no calls out,
no constants elsewhere), since the bytes are copied into the client as they are.
"""
import struct
import sys


def main():
    path, names = sys.argv[1], sys.argv[2:]
    elf = open(path, "rb").read()
    if elf[:4] != b"\x7fELF" or elf[4] != 2 or struct.unpack_from("<H", elf, 18)[0] != 62:
        sys.exit("not an x86-64 ELF64 object")
    shoff = struct.unpack_from("<Q", elf, 40)[0]
    shentsize, shnum, shstrndx = struct.unpack_from("<HHH", elf, 58)
    secs = []
    for i in range(shnum):
        name, typ, _flags, _addr, off, size, link, _info, _align, entsize = struct.unpack_from(
            "<IIQQQQIIQQ", elf, shoff + i * shentsize)
        secs.append((name, typ, off, size, link, entsize))
    names_off = secs[shstrndx][2]

    def sec_name(s):
        end = elf.index(b"\0", names_off + s[0])
        return elf[names_off + s[0]:end].decode()

    text = [i for i, s in enumerate(secs) if sec_name(s) == ".text"]
    if len(text) != 1:
        sys.exit("expected one .text section")
    text = text[0]
    for s in secs:
        if s[1] in (4, 9) and sec_name(s).endswith(".text"):  # SHT_RELA, SHT_REL
            sys.exit("the code has relocations: " + sec_name(s))
    symtab = [s for s in secs if s[1] == 2][0]
    strtab = secs[symtab[4]]
    found = {}
    for k in range(symtab[3] // symtab[5]):
        st_name, st_info, _other, st_shndx, st_value, st_size = struct.unpack_from(
            "<IBBHQQ", elf, symtab[2] + k * symtab[5])
        end = elf.index(b"\0", strtab[2] + st_name)
        nm = elf[strtab[2] + st_name:end].decode()
        if nm in names and st_shndx == text and (st_info & 0xF) == 2:  # STT_FUNC
            found[nm] = (st_value, st_size)
    toff = secs[text][2]
    for nm in names:
        if nm not in found:
            sys.exit("no function " + nm)
        at, size = found[nm]
        code = elf[toff + at:toff + at + size]
        # (as gen.c has them: seventeen to a line, the last line closing the array)
        rows = [", ".join("0x%02X" % b for b in code[i:i + 17]) for i in range(0, len(code), 17)]
        print("static const u8 code_%s[] = {" % nm)
        print(",\n".join("    " + r for r in rows) + "};")


main()
