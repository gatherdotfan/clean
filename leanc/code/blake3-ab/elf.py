#!/usr/bin/env python3
"""elf.py FILE... : each x86-64 ELF's allocated sections (name, size) and its relocation types, counted."""
import struct, sys, collections
for path in sys.argv[1:]:
    e = open(path, "rb").read()
    shoff = struct.unpack_from("<Q", e, 40)[0]
    shentsize, shnum, shstrndx = struct.unpack_from("<HHH", e, 58)
    secs = [struct.unpack_from("<IIQQQQIIQQ", e, shoff + i * shentsize) for i in range(shnum)]
    no = secs[shstrndx][4]
    nm = lambda s: e[no + s[0]:e.index(b"\0", no + s[0])].decode()
    alloc = [(nm(s), s[5]) for s in secs if s[2] & 2 and s[5]]
    rel = collections.Counter()
    for s in secs:
        if s[1] == 4:
            for k in range(s[5] // 24):
                rel[struct.unpack_from("<Q", e, s[4] + 24 * k + 8)[0] & 0xffffffff] += 1
    print(path, alloc, dict(rel))
