#!/usr/bin/env python3
"""Runs a command with one system call made to fail, by a seccomp filter (no root needed).

    tests/fail_syscall.py NR ERRNO CMD [ARGS...]

Every call of system call number NR (x86-64 numbering) by CMD and anything it starts fails at once with
ERRNO, without the kernel doing it; every other call is left alone. For example 74 5 makes every fsync fail
with EIO, as it does when the disk loses a write it had taken.
"""
import ctypes
import os
import struct
import sys

if len(sys.argv) < 4:
    sys.exit(__doc__)
nr, err = int(sys.argv[1]), int(sys.argv[2])


def insn(code, jt, jf, k):
    return struct.pack("<HBBI", code, jt, jf, k)


prog = b"".join([
    insn(0x20, 0, 0, 4),                 # A := arch
    insn(0x15, 1, 0, 0xC000003E),        # x86-64: on
    insn(0x06, 0, 0, 0x7FFF0000),        # else allowed (not ours to judge)
    insn(0x20, 0, 0, 0),                 # A := syscall number
    insn(0x15, 0, 1, nr),                # NR:
    insn(0x06, 0, 0, 0x00050000 | err),  #   fails with ERRNO
    insn(0x06, 0, 0, 0x7FFF0000),        # anything else: allowed
])
buf = ctypes.create_string_buffer(prog, len(prog))
fprog = struct.pack("<HxxxxxxQ", len(prog) // 8, ctypes.addressof(buf))
fbuf = ctypes.create_string_buffer(fprog, len(fprog))
libc = ctypes.CDLL(None, use_errno=True)
libc.prctl.argtypes = [ctypes.c_int] + [ctypes.c_ulong] * 4
# PR_SET_NO_NEW_PRIVS, then PR_SET_SECCOMP with SECCOMP_MODE_FILTER
if libc.prctl(38, 1, 0, 0, 0) != 0 or libc.prctl(22, 2, ctypes.addressof(fbuf), 0, 0) != 0:
    sys.exit(f"fail_syscall: the filter could not be installed (errno {ctypes.get_errno()})")
os.execvp(sys.argv[3], sys.argv[3:])
