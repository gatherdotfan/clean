#!/usr/bin/env python3
"""Makes lib/Encoding/ZstdCode.lean: libzstd's decoder as machine code the client runs.

  python3 leanc/code/zstd.py TOOLS OUT.lean [WORK]

TOOLS is the bin directory of the Lean toolchain that lean-toolchain names (its clang and ld.lld: one pinned
compiler, so that anyone makes the same bytes); WORK, where the objects go (build/zstd). `make zstd-code`
writes the file, and `make check-zstd-code` (CI) requires it to be what this makes from the source, byte for
byte.

The source is libzstd 1.5.7's decoder, as it is upstream (leanc/code/zstd/lib, under its BSD licence), with
PATCH below applied to a copy, and shim.c, the glue. It is compiled with no C library (stub/ stands in for the headers it names) into one piece
that runs wherever it is put: the link must leave no relocation that is not relative to the code itself,
and nothing but the code and its constants (no data it would write, no table of addresses).
"""
import base64
import os
import shutil
import struct
import subprocess
import sys

SOURCES = [
    "lib/common/entropy_common.c",
    "lib/common/error_private.c",
    "lib/common/fse_decompress.c",
    "lib/common/xxhash.c",
    "lib/common/zstd_common.c",
    "lib/decompress/huf_decompress.c",
    "lib/decompress/huf_decompress_amd64.S",
    "lib/decompress/zstd_ddict.c",
    "lib/decompress/zstd_decompress.c",
    "lib/decompress/zstd_decompress_block.c",
    "shim.c",
]

FLAGS = [
    "-target", "x86_64-unknown-linux-gnu", "-O2", "-fPIC", "-fvisibility=hidden", "-ffreestanding",
    "-fno-stack-protector", "-fno-asynchronous-unwind-tables", "-fno-unwind-tables", "-fno-ident",
    "-fno-addrsig", "-nostdinc",
    "-DDEBUGLEVEL=0", "-DZSTD_LEGACY_SUPPORT=0", "-DZSTD_TRACE=0", "-DZSTD_STRIP_ERROR_STRINGS",
    "-DZSTD_HAVE_WEAK_SYMBOLS=0", "-DXXH_NAMESPACE=ZSTD_",
    # (the Lean toolchain ships no intrinsics headers: plain C, which clang makes the same vector moves of)
    "-DZSTD_NO_INTRINSICS",
    # (Huffman-coded literals by the loops that check each stream ends where its bits do, as Zstd.lean does:
    # the faster ones only count what they wrote)
    "-DHUF_DISABLE_FAST_DECODE",
    # (and one symbol at a time: the two-symbol loops let the last code run past the start of its stream)
    "-DHUF_FORCE_DECOMPRESS_X1",
]

# The one change to libzstd: a copy may not reach back further than the frame's window (RFC 8878; Zstd.lean
# refuses it). libzstd refuses only what it no longer holds, which is more than the window: here the window,
# as shim.c sets it in windowLimit, is checked as each sequence is decoded (an offset past it is made one that
# ZSTD_execSequence refuses, as libzstd itself does with an offset of 0).
PATCH = [
    ("lib/decompress/zstd_decompress_internal.h", 1,
     "};  /* typedef'd to ZSTD_DCtx within \"zstd.h\" */",
     "    size_t windowLimit;  /* leanc/code/zstd.py: the furthest a copy may reach back */\n"
     "};  /* typedef'd to ZSTD_DCtx within \"zstd.h\" */"),
    ("lib/decompress/zstd_decompress_block.c", 1,
     "    size_t prevOffset[ZSTD_REP_NUM];\n} seqState_t;",
     "    size_t prevOffset[ZSTD_REP_NUM];\n    size_t windowLimit;\n} seqState_t;"),
    ("lib/decompress/zstd_decompress_block.c", 1,
     "{ U32 i; for (i=0; i<ZSTD_REP_NUM; i++) seqState.prevOffset[i] = dctx->entropy.rep[i]; }",
     "{ U32 i; for (i=0; i<ZSTD_REP_NUM; i++) seqState.prevOffset[i] = dctx->entropy.rep[i]; }\n"
     "        seqState.windowLimit = dctx->windowLimit;"),
    ("lib/decompress/zstd_decompress_block.c", 1,
     "{ U32 i; for (i = 0; i < ZSTD_REP_NUM; i++) seqState.prevOffset[i] = dctx->entropy.rep[i]; }",
     "{ U32 i; for (i = 0; i < ZSTD_REP_NUM; i++) seqState.prevOffset[i] = dctx->entropy.rep[i]; }\n"
     "        seqState.windowLimit = dctx->windowLimit;"),
    ("lib/decompress/zstd_decompress_block.c", 1,
     "{ int i; for (i=0; i<ZSTD_REP_NUM; i++) seqState.prevOffset[i] = dctx->entropy.rep[i]; }",
     "{ int i; for (i=0; i<ZSTD_REP_NUM; i++) seqState.prevOffset[i] = dctx->entropy.rep[i]; }\n"
     "        seqState.windowLimit = dctx->windowLimit;"),
    ("lib/decompress/zstd_decompress_block.c", 1,
     "            seq.offset = offset;\n",
     "            if (UNLIKELY(offset > seqState->windowLimit)) offset = (size_t)-1;\n"
     "            seq.offset = offset;\n"),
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
    work = sys.argv[3] if len(sys.argv) > 3 else "build/zstd"
    upstream = os.path.join(os.path.dirname(os.path.abspath(__file__)), "zstd")
    os.makedirs(work, exist_ok=True)
    # a copy of the source, patched (the copy under the work directory, so that the paths clang sees are the
    # same wherever the repository is: none of them reach the code, but nothing is left to chance)
    here = os.path.join(work, "src")
    if os.path.exists(here):
        shutil.rmtree(here)
    shutil.copytree(upstream, here)
    for path, count, old, new in PATCH:
        with open(os.path.join(here, path)) as f:
            text = f.read()
        if text.count(old) != count:
            sys.exit("%s: the patch does not fit: %r" % (path, old))
        with open(os.path.join(here, path), "w") as f:
            f.write(text.replace(old, new))
    clang = os.path.join(tools, "clang")
    # the compiler's own headers (stddef.h, stdint.h, immintrin.h): where the Lean toolchain puts them, or clang's
    found = [d for d in (os.path.join(tools, "..", "include", "clang"),
                         os.path.join(run([clang, "-print-resource-dir"]).strip(), "include"))
             if os.path.exists(os.path.join(d, "stddef.h"))]
    if not found:
        sys.exit("no stddef.h beside " + clang)
    includes = ["-isystem", os.path.join(here, "stub"), "-isystem", os.path.normpath(found[0]),
                "-I", os.path.join(here, "lib"), "-I", os.path.join(here, "lib", "common")]
    objects = []
    for src in SOURCES:
        obj = os.path.join(work, os.path.basename(src).replace(".", "_") + ".o")
        run([clang] + FLAGS + includes + ["-c", os.path.join(here, src), "-o", obj])
        objects.append(obj)
    image = os.path.join(work, "zstd.elf")
    run([os.path.join(tools, "ld.lld"), "-static", "--no-pie", "--build-id=none", "--emit-relocs",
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
            symtab = secs[s["link"]]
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
        f.write("/-! libzstd 1.5.7's decoder as machine code (%d bytes), made by `leanc/code/zstd.py` from\n"
                "`leanc/code/zstd/`: `make check-zstd-code` requires these bytes to be what that makes. Do not edit. -/\n\n"
                "namespace Zstd\n\n"
                "/-- The code, in Base64; it is entered at its first byte (`Zstd.nativeEntry`). -/\n"
                "def code : String :=\n  \"" % len(code))
        f.write("\\\n  ".join(lines))
        f.write("\"\n\nend Zstd\n")


main()
