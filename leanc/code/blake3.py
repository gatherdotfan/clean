#!/usr/bin/env python3
"""Makes lib/Crypto/Blake3Code.lean: BLAKE3's AVX-512 code, as machine code the client runs (`--blake3 native`).

  python3 leanc/code/blake3.py TOOLS OUT.lean [WORK]

TOOLS is the bin directory of the Lean toolchain that lean-toolchain names (its clang and ld.lld: one pinned
compiler, so that anyone makes the same bytes); WORK, where the objects go (build/blake3). `make blake3-code`
writes the file, and `make check-blake3-code` (CI) requires it to be what this makes from the source, byte for
byte.

The source is BLAKE3 1.8.9 as it is upstream (leanc/code/blake3/lib, unmodified, under CC0 or Apache-2.0):
every compression is done by its hand-written assembly (blake3_avx512_x86-64_unix.S, which an assembler turns
into the same bytes whichever clang it is), and blake3.c's hasher takes the long inputs. glue.c is ours (the
dispatch, AVX-512 always, and the lattice hashes of many inputs at once); entry.S is where the code is entered.
It is all compiled with no C library (stub/ stands in for the headers it names) into one piece that runs
wherever it is put: the link must leave no relocation that is not relative to the code itself, and nothing but
the code and its constants (no data it would write, no table of addresses).
"""
import base64
import os
import struct
import subprocess
import sys

SOURCES = ["entry.S", "glue.c", "lib/blake3.c", "lib/blake3_avx512_x86-64_unix.S"]

FLAGS = [
    "-target", "x86_64-unknown-linux-gnu", "-O3", "-fPIC", "-fvisibility=hidden", "-ffreestanding",
    "-fno-stack-protector", "-fno-asynchronous-unwind-tables", "-fno-unwind-tables", "-fno-ident",
    "-fno-addrsig", "-ffunction-sections", "-nostdinc",
]

# relocations relative to where the code is: R_X86_64_PC32, PLT32, PC64, GOTPCRELX, REX_GOTPCRELX
RELATIVE = {2, 4, 24, 41, 42}


def run(args):
    r = subprocess.run(args, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(" ".join(args) + "\n" + r.stdout + r.stderr)
    return r.stdout


def sections(elf):
    if elf[:4] != b"\x7fELF" or elf[4] != 2 or struct.unpack_from("<H", elf, 18)[0] != 62:
        sys.exit("not an x86-64 ELF64 file")
    shoff = struct.unpack_from("<Q", elf, 40)[0]
    shentsize, shnum, shstrndx = struct.unpack_from("<HHH", elf, 58)
    secs = []
    for i in range(shnum):
        name, typ, flags, addr, off, size, link, info, _align, entsize = struct.unpack_from(
            "<IIQQQQIIQQ", elf, shoff + i * shentsize)
        secs.append(dict(name=name, type=typ, flags=flags, addr=addr, off=off, size=size, link=link,
                         info=info, entsize=entsize))
    names = secs[shstrndx]["off"]
    for s in secs:
        s["name"] = elf[names + s["name"]:elf.index(b"\0", names + s["name"])].decode()
    return secs


def main():
    tools, out = sys.argv[1], sys.argv[2]
    work = sys.argv[3] if len(sys.argv) > 3 else "build/blake3"
    here = os.path.join(os.path.dirname(os.path.abspath(__file__)), "blake3")
    os.makedirs(work, exist_ok=True)
    clang = os.path.join(tools, "clang")
    # the compiler's own headers (stddef.h, stdint.h, stdbool.h): where the Lean toolchain puts them, or clang's
    found = [d for d in (os.path.join(tools, "..", "include", "clang"),
                         os.path.join(run([clang, "-print-resource-dir"]).strip(), "include"))
             if os.path.exists(os.path.join(d, "stddef.h"))]
    if not found:
        sys.exit("no stddef.h beside " + clang)
    # (relative paths, from `here`: none of them reach the code, but nothing is left to chance)
    includes = ["-isystem", "stub", "-isystem", os.path.normpath(os.path.abspath(found[0])), "-I", "lib"]
    objects = []
    for src in SOURCES:
        obj = os.path.abspath(os.path.join(work, os.path.basename(src).replace(".", "_") + ".o"))
        r = subprocess.run([clang] + FLAGS + includes + ["-c", src, "-o", obj], cwd=here, capture_output=True,
                           text=True)
        if r.returncode != 0:
            sys.exit(src + "\n" + r.stdout + r.stderr)
        objects.append(obj)
    image = os.path.join(work, "blake3.elf")
    run([os.path.join(tools, "ld.lld"), "-static", "--no-pie", "--build-id=none", "--emit-relocs", "--gc-sections",
         "-T", os.path.join(here, "flat.ld"), "-o", image] + objects)
    elf = open(image, "rb").read()
    secs = sections(elf)
    text = None
    for s in secs:
        if s["flags"] & 2 and s["size"] > 0:  # SHF_ALLOC
            if s["name"] != ".text" or text is not None:
                sys.exit("the code has a section it would need to be loaded apart: " + s["name"])
            text = s
        if s["type"] == 4:  # SHT_RELA: kept by --emit-relocs, each already applied
            for k in range(s["size"] // s["entsize"]):
                _off, info, _add = struct.unpack_from("<QQq", elf, s["off"] + k * s["entsize"])
                if info & 0xFFFFFFFF not in RELATIVE:
                    sys.exit("%s: relocation of type %d, which would need the code's address" %
                             (s["name"], info & 0xFFFFFFFF))
    if text is None or text["addr"] != 0:
        sys.exit("no code at address 0")
    code = elf[text["off"]:text["off"] + text["size"]]
    text = base64.b64encode(code).decode()
    lines = [text[i:i + 128] for i in range(0, len(text), 128)]
    with open(out, "w") as f:
        f.write("/-! BLAKE3 1.8.9's AVX-512 code and glue as machine code (%d bytes), made by `leanc/code/blake3.py`\n"
                "from `leanc/code/blake3/`: `make check-blake3-code` requires these bytes to be what that makes. Do not\n"
                "edit. -/\n\n"
                "namespace Blake3\n\n"
                "/-- The code, in Base64; it is entered at its first byte (`Blake3.nativeEntry`). -/\n"
                "def code : String :=\n  \"" % len(code))
        f.write("\\\n  ".join(lines))
        f.write("\"\n\nend Blake3\n")


main()
