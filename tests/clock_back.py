#!/usr/bin/env python3
"""Runs a command with a wall clock that is set back an hour each time the command reads it.

    tests/clock_back.py PROGRAM ARGS...
    tests/clock_back.py --check     whether it can: exits 0 if a wall-clock reading here is moved back

The command is traced (ptrace, Linux on x86-64 or arm64): each time its first process returns from
clock_gettime(CLOCK_REALTIME), the seconds written are moved back an hour more than the time before.
That is the wall clock of a virtual machine whose agent sets it to its host's every few seconds, made
worse: a program that measures how long something took as the difference of two wall-clock readings
gets a time below zero. The clocks that only move forward are left alone, and so are the processes the
command starts (they are not traced). Exits as the command does.

Only a reading that reaches the kernel is seen. The client's programs make the system call themselves
when they are traced (untraced, they read the clocks through the vDSO: `Sys.vdsoClock`), so on x86-64
Linux every one is; an x86-64 program run under an emulator on arm64 (Rosetta, qemu) has its readings
answered without a system call, and runs here with its clock as it is.
"""
import ctypes
import os
import platform
import signal as signals
import sys

PTRACE_TRACEME, PTRACE_PEEKDATA, PTRACE_POKEDATA = 0, 2, 5
PTRACE_SYSCALL, PTRACE_SETOPTIONS, PTRACE_GETREGSET = 24, 0x4200, 0x4204
PTRACE_O_TRACESYSGOOD, PTRACE_O_EXITKILL = 1, 0x100000
NT_PRSTATUS, CLOCK_REALTIME, HOUR = 1, 0, 3600
# clock_gettime's number, and where in the registers (struct user_regs_struct of x86-64, user_pt_regs
# of arm64) the number, the first two arguments and the result are
if platform.machine() in ("aarch64", "arm64"):
    SYS_CLOCK_GETTIME, NREGS, NR, ARG0, ARG1, RET = 113, 34, 8, 0, 1, 0
else:
    SYS_CLOCK_GETTIME, NREGS, NR, ARG0, ARG1, RET = 228, 27, 15, 14, 13, 10

libc = ctypes.CDLL(None, use_errno=True)
libc.ptrace.restype = ctypes.c_long
libc.ptrace.argtypes = [ctypes.c_long, ctypes.c_long, ctypes.c_void_p, ctypes.c_void_p]
libc.syscall.restype = ctypes.c_long


class Iovec(ctypes.Structure):
    _fields_ = [("base", ctypes.c_void_p), ("length", ctypes.c_size_t)]


def ptrace(request, pid, addr, data):
    ctypes.set_errno(0)
    r = libc.ptrace(request, pid, addr, data)
    if r == -1 and ctypes.get_errno() != 0:
        raise OSError(ctypes.get_errno(), f"ptrace {request}")
    return r


def trace(pid):
    """Follows the stopped process `pid` to its end, setting its wall clock back; returns its exit code."""
    ptrace(PTRACE_SETOPTIONS, pid, None, PTRACE_O_TRACESYSGOOD | PTRACE_O_EXITKILL)
    regs = (ctypes.c_ulonglong * NREGS)()
    iov = Iovec(ctypes.addressof(regs), ctypes.sizeof(regs))
    entering = True
    call = (0, 0, 0)
    readings = 0
    signal = 0
    while True:
        ptrace(PTRACE_SYSCALL, pid, None, signal)
        signal = 0
        _, status = os.waitpid(pid, 0)
        if os.WIFEXITED(status):
            return os.WEXITSTATUS(status)
        if os.WIFSIGNALED(status):
            return 128 + os.WTERMSIG(status)
        stop = os.WSTOPSIG(status)
        if stop != (signals.SIGTRAP | 0x80):
            signal = stop  # a signal for the process, passed on
            continue
        ptrace(PTRACE_GETREGSET, pid, NT_PRSTATUS, ctypes.addressof(iov))
        if entering:
            # (arm64 returns the result where the first argument was: what the call was is kept from here)
            call = (regs[NR], regs[ARG0], regs[ARG1])
            entering = False
            continue
        entering = True
        nr, clock, at = call
        if nr == SYS_CLOCK_GETTIME and clock == CLOCK_REALTIME and regs[RET] == 0:
            readings += 1
            seconds = ptrace(PTRACE_PEEKDATA, pid, at, None)
            ptrace(PTRACE_POKEDATA, pid, at, seconds - HOUR * readings)


def read_wall_clock():
    """The wall clock's seconds, by the system call itself (as the client's programs read it)."""
    ts = (ctypes.c_long * 2)()
    if libc.syscall(SYS_CLOCK_GETTIME, CLOCK_REALTIME, ctypes.byref(ts)) != 0:
        sys.exit(2)
    return ts[0]


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    check = sys.argv[1] == "--check"
    pid = os.fork()
    if pid == 0:
        ptrace(PTRACE_TRACEME, 0, None, None)
        if check:
            os.kill(os.getpid(), signals.SIGSTOP)
            first = read_wall_clock()
            second = read_wall_clock()
            # the first moved back an hour, the second two
            os._exit(0 if first - second >= HOUR - 60 else 1)
        os.execvp(sys.argv[1], sys.argv[1:])
    os.waitpid(pid, 0)  # stopped: at the exec, or by itself
    sys.exit(trace(pid))


main()
