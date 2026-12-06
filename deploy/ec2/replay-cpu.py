#!/usr/bin/env python3
"""Run one Linux replay and write its per-process accounting to OUTPUT.tsv."""

import csv
import ctypes
import errno
import os
from pathlib import Path
import signal
import sys

# Observe lifecycle events only. An exit-stop leaves /proc available even for a
# worker that started and exited between successive process samples.
TRACEME, CONT, SETOPTIONS = 0, 7, 0x4200
TRACE_CHILDREN = 0x2 | 0x4 | 0x8  # PTRACE_O_TRACEFORK, TRACEVFORK, TRACECLONE
TRACE_EXEC, TRACE_EXIT, EXITKILL = 0x10, 0x40, 0x100000
EVENT_EXIT = 6
libc = ctypes.CDLL(None, use_errno=True)
libc.ptrace.restype = ctypes.c_long


def trace(request, pid, data=0):
    if libc.ptrace(request, pid, None, ctypes.c_void_p(data)) == -1:
        err = ctypes.get_errno()
        raise OSError(err, os.strerror(err))


def status_fields(tid):
    with open(f'/proc/{tid}/status') as status:
        return dict(line.rstrip('\n').split(':', 1) for line in status)


def account_exit(tid, records):
    fields = status_fields(tid)
    pid = int(fields['Tgid'])
    # Use thread counters, including for the leader. /proc/PID/stat would
    # include the other threads. Fields 14 and 15 exclude waited-for children.
    stat = Path(f'/proc/{tid}/task/{tid}/stat').read_text().rsplit(')', 1)[1].split()
    row = records[pid]
    row['user'] += int(stat[11])
    row['sys'] += int(stat[12])
    if 'VmHWM' in fields:
        row['rss'] = max(row['rss'], int(fields['VmHWM'].split()[0]))
    if tid == pid:
        row['comm'] = fields['Name'].strip()


def observe(command):
    root = os.fork()
    if root == 0:
        try:
            os.setpgid(0, 0)
            trace(TRACEME, 0)
            os.kill(os.getpid(), signal.SIGSTOP)
            os.execvp(command[0], command)
        except OSError as err:
            print(f'replay-cpu: {err}', file=sys.stderr, flush=True)
            os._exit(127)

    _, initial = os.waitpid(root, 0)
    if not os.WIFSTOPPED(initial):
        raise RuntimeError('cannot trace the replay process on this Linux host')
    try:
        trace(SETOPTIONS, root, TRACE_CHILDREN | TRACE_EXEC | TRACE_EXIT | EXITKILL)
    except OSError:
        os.kill(root, signal.SIGKILL)
        raise

    def stop_replay(_sig, _frame):
        # The sweep found a mismatch. Interrupt only this replay and finish
        # collecting the workers' exit counters before returning to the sweep.
        try:
            os.killpg(root, signal.SIGKILL)
        except ProcessLookupError:
            pass

    signal.signal(signal.SIGUSR1, stop_replay)
    signal.signal(signal.SIGTERM, stop_replay)
    signal.signal(signal.SIGINT, stop_replay)

    records = {}
    seen = set()
    root_status = None
    pid, status = root, initial
    while True:
        if os.WIFSTOPPED(status):
            sig = os.WSTOPSIG(status)
            event = status >> 16
            if pid not in seen:
                fields = status_fields(pid)
                tgid = int(fields['Tgid'])
                if tgid not in records:
                    records[tgid] = dict(ppid=int(fields['PPid']), comm='', user=0, sys=0, rss=0)
                seen.add(pid)
                if sig == signal.SIGSTOP:  # first stop of a newly attached task
                    sig = 0
            if event == EVENT_EXIT:
                account_exit(pid, records)
            try:
                trace(CONT, pid, 0 if event else sig)
            except OSError as err:
                if err.errno != errno.ESRCH:
                    raise
        else:
            seen.discard(pid)
            if pid == root:
                root_status = os.waitstatus_to_exitcode(status)
        try:
            pid, status = os.waitpid(-1, 0)
        except ChildProcessError:
            break
    return root_status, records


def main():
    if len(sys.argv) < 4 or sys.argv[2] != '--':
        sys.exit('usage: replay-cpu.py OUTPUT.tsv -- COMMAND [ARG ...]')
    code, records = observe(sys.argv[3:])
    hz = os.sysconf('SC_CLK_TCK')
    with open(sys.argv[1], 'x', newline='') as output:
        writer = csv.writer(output, delimiter='\t', lineterminator='\n')
        writer.writerow(['pid', 'ppid', 'comm', 'user_s', 'sys_s', 'max_rss_kib'])
        for pid, row in records.items():
            writer.writerow([pid, row['ppid'], row['comm'], f"{row['user'] / hz:.6f}",
                             f"{row['sys'] / hz:.6f}", row['rss']])
    return code if code >= 0 else 128 - code


if __name__ == '__main__':
    sys.exit(main())
