#!/usr/bin/env python3
"""Test bed 1b (runs/bed1b-plan.md): the cells that decide which merged flags and which compiler build the next live
run uses, replayed offline on run 4's state and blocks. testbed.py varies one factor at a time; this runs fixed cells,
each a build (A: `make`, B: `make LEANC_FLAGS=...`) and a set of flags beyond one baseline, with these passes:

  compare  ROUNDS rounds, interleaved (every compare cell once per round), of COUNT blocks each on a fresh state copy;
  once     one pass of COUNT blocks (accuracy and counting cells);
  restart  the replay followed as a node does (--live, no network: --fetchers 0), stopped with SIGTERM at each of the
           KILLS points and started again from the state it saved, which is how a node resumes; the last segment
           ends after the range's last block;
  long     the longest stretch of blocks without a hole that the state can start from (or LONG blocks of it), with
           memory sampled.

A cell with --verified-record or --warm-programs is primed: one pass (PRIME blocks, same build and flags) on a fresh
copy writes STATE/replay/verified.bin and warm-programs.bin (and warm-code.bin with --warm-code), and each measured
pass starts from a fresh copy holding those files (the restart cells make their own, segment by segment: a segment
starts with the records the one before wrote at its stop, made on other blocks than its own).

Every replay runs under timeout(1) and deploy/ec2/replay-cpu.py (CPU and peak RSS of each process), with PSS and RSS
of each of its processes sampled every SAMPLE seconds. Its bank hashes must MATCH the blocks' footers, and the hash
worked out for each slot must equal the first one seen for it (out/reference.tsv); a cell stops at the first
difference, and the others go on (the exit status is then 1). Without --live the per-block lines give the time per
block; with it, the `timing: slot N: ... · T ms` lines (a block whose hash differs is said separately), and each
segment's saved bank hash is checked against the reference for its slot.

One row per pass goes to OUT/results.tsv (time per block p50/p90/p99 for the run's blocks 1-20, 21-100 and all, CPU,
memory, the shared-code arena from the `mem` lines), one per cell to OUT/summary.tsv (medians over the rounds); each
pass's log, command, cpu.tsv and mem.tsv are in OUT/<cell>/<pass>/.

The replays run in a network namespace holding only loopback (testbed.py's), started with sudo if needed.

  deploy/ec2/bed1b.py --plan --count 1000 --rounds 3                     # the cells and passes, nothing run
  deploy/ec2/bed1b.py --state /data/run4/state-pre --blocks /data/run4/step2/blocks \\
      --binary-a A/build/leansol --binary-b B/build/leansol --out /data/bed1b
"""

import argparse
from collections import namedtuple
import csv
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import signal
import socket
import statistics
import struct
import subprocess
import sys
import tempfile
import threading
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from testbed import offline, copy_mode  # noqa: E402

BASELINE = ["--workers", "7", "--worker-spin-us", "0", "--blake3", "native", "--store-hints", "--timing",
            "--critical-path"]
STUBS = ["--main-program-stubs", "--verified-record"]
SHARED = STUBS + ["--shared-code"]
WARM = SHARED + ["--warm-programs"]
FORK = WARM + ["--warm-programs-fork"]
CODE = FORK + ["--warm-code"]
LEANC_FLAGS_B = "--regalloc-inline-eq --regalloc-inline-rt --regalloc-spill-weight --regalloc-holes"

Cell = namedtuple("Cell", "name build flags kind question")


def cells(save_every):
    saves = ["--save-every", str(save_every)]
    return [
        Cell("1", "A", [], "compare", "baseline"),
        Cell("2", "B", [], "compare", "the compiler build"),
        Cell("3", "A", STUBS, "compare", "stubs + verified record"),
        Cell("4", "A", SHARED, "compare", "3 + shared code"),
        Cell("5", "A", WARM, "compare", "4 + warm programs"),
        Cell("6", "A", FORK, "compare", "4 + warm programs before the fork"),
        Cell("7", "B", CODE, "compare", "everything: the run 5 candidate (6's flags + --warm-code)"),
        Cell("10", "A", ["--dispatch", "8"], "compare", "dispatch 8 vs cell 1"),
        # (--give-back acts after a save, a turn or a payout's end: none come in run 4's range unless saved)
        Cell("11-0", "A", saves, "compare", "control for 11: the same saves"),
        Cell("11", "A", saves + ["--give-back", "8"], "compare", "give-back 8 vs 11-0"),
        Cell("12", "A", ["--stakes-cache"], "compare", "stakes cache vs cell 1"),
        Cell("13", "B", ["--token-native", "shadow"], "once", "accuracy: stops at a difference"),
        Cell("14", "A", ["--conflicts"], "once", "measurement only"),
        Cell("8A", "A", FORK, "restart", "restart gain and resume, build A"),
        Cell("8B", "B", FORK, "restart", "restart gain and resume, build B"),
        # (each segment after the first starts with the warm-code record the one before wrote at its stop, made on
        # other blocks than those it runs: the fair test, as a node restarting uses it)
        Cell("8AW", "A", CODE, "restart", "8A + --warm-code, its record from the segment before"),
        Cell("8BW", "B", CODE, "restart", "8B + --warm-code, its record from the segment before"),
        Cell("9-5", "A", WARM, "long", "long stretch, cell 5's flags (memory)"),
        Cell("9-6", "A", FORK, "long", "long stretch, cell 6's flags (memory)"),
    ]


def primed(cell):
    return cell.kind in ("compare", "once", "long") and ("--verified-record" in cell.flags or "--warm-programs" in cell.flags)


# ---- the blocks: each file's slot and parent (the first data shred's header, after the file's 104 bytes)

BLOCK_FILE = re.compile(r"(0|[1-9][0-9]*)\.block")


def block_parent(path):
    with open(path, "rb") as f:
        head = f.read(104 + 88)
    if len(head) < 104 + 88:
        raise ValueError(f"{path}: too short for a saved block")
    slot = struct.unpack_from("<Q", head, 104 + 65)[0]
    parent_offset = struct.unpack_from("<H", head, 104 + 83)[0]
    if parent_offset == 0 or parent_offset > slot:
        raise ValueError(f"{path}: parent offset {parent_offset} for slot {slot}")
    return slot, slot - parent_offset


def start_of(state):
    """The slot a replay of `state` starts from, and whether it resumes (STATE/live/bank.bin, as testbed.py)."""
    bank = state / "live/bank.bin"
    if bank.exists():
        return struct.unpack_from("<Q", bank.read_bytes(), 8)[0], True
    return json.loads((state / "state.json").read_text())["slot"], False


def chain(blocks, start):
    """The blocks after `start`, each built on the one before, up to the first hole (a block whose parent is not the
    last of the chain and is above it: a block executed and not kept). Files of other forks are passed over."""
    files = sorted((int(m[1]), p) for p in blocks.iterdir() if (m := BLOCK_FILE.fullmatch(p.name)) and int(m[1]) > start)
    out, tip, forks, hole = [], start, 0, None
    for slot, path in files:
        named, parent = block_parent(path)
        if named != slot:
            raise ValueError(f"{path} holds slot {named}")
        if parent == tip:
            out.append(slot)
            tip = slot
        elif parent < tip:
            forks += 1
        else:
            hole = (slot, parent)
            break
    return out, forks, hole


# ---- one replay

DETAIL = re.compile(r"^slot (\d+): \d+ transactions \(\d+ failed\), .* · (\d+) ms$")
LIVE_DETAIL = re.compile(r"^timing: slot (\d+): \d+ transactions \(\d+ failed\), .* · (\d+) ms$")
VERDICT = re.compile(r"^\s*the block's (\S+)\s+(MATCH|\(differs\))")
WORKED = re.compile(r"^  bank hash  (\S+)$")
CRIT = re.compile(r"^timing: slot \d+: critical path: (\d+) us over .* of them \d+ it did not wait for, (\d+) us\)")
CONFLICTS = re.compile(r"^conflicts: slot \d+ after \d+: (\d+) transactions; (\d+) use .* (\d+) more wait on those in the block; (\d+) free")
SHARED_LINE = re.compile(r"shared machine code: (\d+) MB in its memory file, (\d+) MB of runs made of (\d+) MB")
STARTED = re.compile(r"^state +slot (\d+), bank hash (\S+)")
SAVED = re.compile(r"^state +saved at slot (\d+), bank hash (\S+)")
NOTES = re.compile(r"^(programs +warmed .*|programs +code to translate ahead .*|stakes cache .*|leansol replay: .*)$")


def proc_stat(pid):
    try:
        text = Path(f"/proc/{pid}/stat").read_text()
    except OSError:
        return None
    fields = text.rsplit(")", 1)[1].split()
    return int(fields[1]), int(fields[2])  # ppid, pgrp


def children(pid):
    out = []
    for entry in os.listdir("/proc"):
        if entry.isdigit():
            st = proc_stat(entry)
            if st and st[0] == pid:
                out.append(int(entry))
    return out


def group(pgrp):
    out = []
    for entry in os.listdir("/proc"):
        if entry.isdigit():
            st = proc_stat(entry)
            if st and st[1] == pgrp:
                out.append(int(entry))
    return out


def rollup(pid):
    """Rss and Pss (KiB) of process `pid`, and its name; None once it is gone."""
    try:
        fields = dict(line.split(":", 1) for line in Path(f"/proc/{pid}/smaps_rollup").read_text().splitlines()[1:])
        comm = Path(f"/proc/{pid}/comm").read_text().strip()
        return int(fields["Rss"].split()[0]), int(fields["Pss"].split()[0]), comm
    except (OSError, KeyError, ValueError):
        return None


class Sampler(threading.Thread):
    """Every `every` seconds, PSS and RSS of each process in the replay's process group (replay-cpu.py makes the
    replay a group leader; its workers and checkers stay in the group)."""

    def __init__(self, timeout_pid, path, every):
        super().__init__(daemon=True)
        self.timeout_pid, self.path, self.every = timeout_pid, path, every
        self.stop, self.root, self.sums, self.started = threading.Event(), None, [], time.monotonic()

    def find_root(self):
        for tracer in children(self.timeout_pid):
            for root in children(tracer):
                return root
        return None

    def run(self):
        with open(self.path, "x") as out:
            out.write("t_s\tpid\tcomm\trss_kib\tpss_kib\n")
            while True:
                if self.root is None:
                    self.root = self.find_root()
                if self.root is not None:
                    t, rss, pss = time.monotonic() - self.started, 0, 0
                    for pid in group(self.root):
                        if (r := rollup(pid)) is not None:
                            out.write(f"{t:.1f}\t{pid}\t{r[2]}\t{r[0]}\t{r[1]}\n")
                            rss, pss = rss + r[0], pss + r[1]
                    if rss:
                        self.sums.append((rss, pss))
                    out.flush()
                if self.stop.wait(self.every if self.root is not None else 0.2):
                    return


def pct(values, p):
    if not values:
        return ""
    s = sorted(values)
    return s[max(0, (len(s) * p + 99) // 100 - 1)]


class Pass:
    """One replay (`replay` and its arguments), its log and accounting in `where`."""

    def __init__(self, binary, args, where, timeout_s, every, live=False, stop_after=None, reference=None):
        self.binary, self.args, self.where, self.timeout_s, self.every = binary, args, where, timeout_s, every
        self.live, self.stop_after, self.reference = live, stop_after, reference
        self.slots, self.durations, self.matches, self.worked = [], [], 0, {}
        self.problem, self.notes, self.started_at, self.saved = "", [], None, None
        self.crit, self.unrelated, self.conflicts, self.shared = 0, 0, [0, 0, 0, 0], None
        self.signalled = False

    def line(self, line, sampler):
        if self.problem:
            return
        if (m := (LIVE_DETAIL if self.live else DETAIL).match(line)):
            self.slots.append(int(m[1]))
            self.durations.append(int(m[2]))
            if self.live:
                self.matches += 1  # (a live run says a block apart, untimed, when its hash differs)
                if self.stop_after is not None and int(m[1]) >= self.stop_after and not self.signalled:
                    # (the stop a node is given: it saves the state of its last block made final, and ends)
                    root = sampler.root or sampler.find_root()
                    if root:
                        os.kill(root, signal.SIGTERM)
                        self.signalled = True
        elif self.live and DETAIL.match(line):
            self.problem = f"MISMATCH: {line.strip()}"
        elif (m := WORKED.match(line)):
            if self.slots:
                self.worked[self.slots[-1]] = m[1]
        elif (m := VERDICT.match(line)):
            slot = self.slots[-1] if self.slots else "?"
            if m[2] != "MATCH":
                self.problem = f"MISMATCH at slot {slot}"
            elif "SIGNATURES DO NOT VERIFY" in line:
                self.problem = line.strip()
            else:
                self.matches += 1
                ref = self.reference.get(slot) if self.reference is not None else None
                if ref is not None and self.worked.get(slot) != ref:
                    self.problem = f"MISMATCH with the reference at slot {slot}"
        elif (m := CRIT.match(line)):
            self.crit += int(m[1])
            self.unrelated += int(m[2])
        elif (m := CONFLICTS.match(line)):
            for k in range(4):
                self.conflicts[k] += int(m[k + 1])
        elif (m := SHARED_LINE.search(line)):
            self.shared = (int(m[1]), int(m[2]), int(m[3]))
        elif (m := STARTED.match(line)):
            self.started_at = (int(m[1]), m[2])
        elif (m := SAVED.match(line)):
            self.saved = (int(m[1]), m[2])
        if NOTES.match(line) and len(self.notes) < 6:
            self.notes.append(line.strip())

    def run(self):
        self.where.mkdir(parents=True)
        argv = [str(self.binary), "replay", *self.args]
        (self.where / "command").write_text(shlex.join(argv) + "\n")
        command = ["timeout", "-k", "60", str(self.timeout_s), sys.executable, str(HERE / "replay-cpu.py"),
                   str(self.where / "cpu.tsv"), "--", *argv]
        began = time.monotonic()
        with (self.where / "replay.log").open("x") as log, subprocess.Popen(
                command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace") as proc:
            sampler = Sampler(proc.pid, self.where / "mem.tsv", self.every)
            sampler.start()
            try:
                for line in proc.stdout:
                    log.write(line)
                    was = self.problem
                    self.line(line, sampler)
                    if self.problem and not was:
                        # (replay-cpu.py stops the replay on SIGUSR1 and still writes every process's accounting)
                        for tracer in children(proc.pid):
                            os.kill(tracer, signal.SIGUSR1)
            except BaseException:
                proc.kill()
                raise
            finally:
                rc = proc.wait()
                sampler.stop.set()
                sampler.join()
        self.wall = time.monotonic() - began
        self.rc = rc
        self.samples = sampler.sums
        if not self.problem:
            if rc == 124 or rc == 137:
                self.problem = f"timeout ({self.timeout_s} s)"
            elif rc and not (self.live and self.signalled and rc in (0, 143)):
                self.problem = f"exit {rc}" + (f": {self.notes[-1]}" if self.notes and self.notes[-1].startswith("leansol replay:") else "")
        return self

    def cpu(self):
        try:
            with (self.where / "cpu.tsv").open() as f:
                rows = list(csv.DictReader(f, delimiter="\t"))
        except OSError:
            return "", "", ""
        total = sum(float(r["user_s"]) + float(r["sys_s"]) for r in rows)
        pids = {int(r["pid"]) for r in rows}
        main = [r for r in rows if int(r["ppid"]) not in pids]
        main_cpu = sum(float(r["user_s"]) + float(r["sys_s"]) for r in main)
        rss = max((int(r["max_rss_kib"]) for r in rows), default=0)
        return f"{total:.1f}", f"{main_cpu:.1f}", rss // 1024


COLUMNS = ["cell", "build", "round", "pass", "flags", "status", "blocks", "match", "first_slot", "last_slot", "wall_s",
           "p50_1_20", "p90_1_20", "p99_1_20", "p50_21_100", "p90_21_100", "p99_21_100", "p50_all", "p90_all", "p99_all",
           "mean_all", "cpu_s", "main_cpu_s", "max_rss_mib", "pss_peak_mib", "pss_mean_mib", "rss_peak_mib", "samples",
           "shared_code_mib", "shared_made_mib", "crit_unrelated_pct", "conflicts_free_pct", "saved", "notes", "log"]


def row(cell, rnd, name, p, out):
    d = p.durations
    first, rest = d[:20], d[20:100]
    cpu, main_cpu, rss = p.cpu()
    pss = [s[1] for s in p.samples]
    free = f"{100 * p.conflicts[3] / p.conflicts[0]:.1f}" if p.conflicts[0] else ""
    return [cell.name, cell.build, rnd, name, shlex.join(cell.flags), p.problem or "ok", len(p.slots), p.matches,
            p.slots[0] if p.slots else "", p.slots[-1] if p.slots else "", f"{p.wall:.1f}",
            pct(first, 50), pct(first, 90), pct(first, 99), pct(rest, 50), pct(rest, 90), pct(rest, 99),
            pct(d, 50), pct(d, 90), pct(d, 99), f"{statistics.mean(d):.1f}" if d else "", cpu, main_cpu, rss,
            max(pss) // 1024 if pss else "", int(statistics.mean(pss)) // 1024 if pss else "",
            max(s[0] for s in p.samples) // 1024 if p.samples else "", len(p.samples),
            p.shared[0] if p.shared else "", p.shared[1] if p.shared else "",
            f"{100 * p.unrelated / p.crit:.1f}" if p.crit else "", free,
            f"{p.saved[0]} {p.saved[1]}" if p.saved else "", " | ".join(p.notes), str(p.where.relative_to(out))]


# ---- the bed

class Bed:
    def __init__(self, args):
        self.args = args
        self.out = args.out
        self.binary = {"A": args.binary_a, "B": args.binary_b}
        self.reference = {}
        self.failed = []
        self.stopped = set()

    def fresh(self, work, extra=None):
        state = Path(tempfile.mkdtemp(prefix="state-", dir=work)) / "state"
        subprocess.run(["cp", "-aL", self.mode, "--", str(self.args.state), str(state)], check=True)
        if extra:
            (state / "replay").mkdir(exist_ok=True)
            for f in extra:
                shutil.copy2(f, state / "replay" / f.name)
        return state

    def selected(self, work, slots):
        d = Path(tempfile.mkdtemp(prefix="blocks-", dir=work))
        names = [str(self.args.blocks / f"{s}.block") for s in slots]
        for k in range(0, len(names), 500):
            subprocess.run(["cp", "--reflink=auto", "-t", str(d), "--", *names[k:k + 500]], check=True)
        return d

    def timeout(self, n):
        return int(self.args.timeout_base + n * self.args.timeout_ms_per_block / 1000)

    def record(self, cell, rnd, name, p):
        r = row(cell, rnd, name, p, self.out)
        self.writer.writerow(r)
        self.tsv.flush()
        self.rows.append(r)
        print(f"{cell.name:5} {cell.build} r{rnd} {name:10} {r[5]:8} blocks {r[6]} MATCH {r[7]} p50 1-20/21-100/all "
              f"{r[11]}/{r[14]}/{r[17]} ms p99 {r[19]} cpu {r[21]} s pss peak {r[24]} MiB", flush=True)
        if not p.live:
            for slot, h in p.worked.items():
                if slot not in self.reference:
                    self.reference[slot] = h
                    self.ref_file.write(f"{slot}\t{h}\n")
            self.ref_file.flush()
        if p.problem:
            self.failed.append(f"{cell.name} {name} round {rnd}: {p.problem}")
            self.stopped.add(cell.name)

    def replay(self, cell, state, blocks, n, where, live=False, stop_after=None):
        args = ["--state", str(state), "--blocks", str(blocks)]
        if live:
            args += ["--live", "--fetchers", "0", "--node", "127.0.0.1:9"]
        else:
            args += ["--count", str(n)] + (["--resume"] if self.resume else [])
        args += BASELINE + cell.flags
        return Pass(self.binary[cell.build], args, where, self.timeout(n), self.args.sample_every, live=live,
                    stop_after=stop_after, reference=self.reference).run()

    def prime(self, cell, work):
        n = self.args.prime_count
        state = self.fresh(work)
        blocks = self.selected(work, self.chain[:n])
        p = self.replay(cell, state, blocks, n, self.out / cell.name / "prime")
        ok = not p.problem and p.matches == n
        if not p.problem and p.matches != n:
            p.problem = f"{p.matches} MATCH of {n}"
        self.record(cell, 0, "prime", p)
        files = []
        if ok:
            keep = self.out / cell.name / "prime" / "files"
            keep.mkdir()
            for name in ("verified.bin", "warm-programs.bin", "warm-code.bin"):
                src = state / "replay" / name
                wanted = (name == "verified.bin" and "--verified-record" in cell.flags) or \
                         (name == "warm-programs.bin" and "--warm-programs" in cell.flags) or \
                         (name == "warm-code.bin" and "--warm-code" in cell.flags)
                if wanted:
                    if not src.is_file():
                        self.failed.append(f"{cell.name} prime: no {src.name} written")
                        self.stopped.add(cell.name)
                        return None
                    shutil.copy2(src, keep / name)
                    files.append(keep / name)
        shutil.rmtree(state.parent)
        shutil.rmtree(blocks)
        return files if ok else None

    def measured(self, cell, rnd, n, work, name, extra):
        state = self.fresh(work, extra)
        blocks = self.selected(work, self.chain[:n])
        p = self.replay(cell, state, blocks, n, self.out / cell.name / name)
        if not p.problem and (p.matches != n or len(p.slots) != n or p.slots != self.chain[:n]):
            p.problem = f"{p.matches} MATCH, {len(p.slots)} blocks of {n}"
        self.record(cell, rnd, "measured" if cell.kind != "long" else "long", p)
        shutil.rmtree(state.parent)
        shutil.rmtree(blocks)

    def restart(self, cell, work):
        n = min(self.args.restart_count, len(self.chain))
        kills = [k for k in self.kills(n)]
        # (the blocks after the range's last, a few, so that its last blocks can be made final)
        slots = self.chain[:min(len(self.chain), n + 32)]
        state = self.fresh(work)
        blocks = self.selected(work, slots)
        at, executed, saved_at = 0, [], self.start
        for seg, end in enumerate(kills + [n], start=1):
            target = self.chain[end - 1]
            p = self.replay(cell, state, blocks, end - at + 64, self.out / cell.name / f"segment-{seg}", live=True,
                            stop_after=target)
            if not p.problem and not p.signalled:
                p.problem = f"slot {target} never executed"
            if not p.problem and p.saved is None:
                p.problem = "no state saved at the stop"
            if not p.problem and (p.started_at is None or p.started_at[0] != saved_at):
                p.problem = f"started from slot {p.started_at[0] if p.started_at else '?'}, not {saved_at}"
            if not p.problem and p.saved and self.reference.get(p.saved[0]) not in (None, p.saved[1]):
                p.problem = f"MISMATCH: saved bank hash at slot {p.saved[0]} differs from the reference"
            self.record(cell, 0, f"segment-{seg}", p)
            if p.problem:
                break
            executed += p.slots
            saved_at = p.saved[0]
            at = self.chain.index(saved_at) + 1 if saved_at in self.chain else at
        if cell.name not in self.stopped:
            missing = [s for s in self.chain[:n] if s not in set(executed)]
            if missing:
                self.failed.append(f"{cell.name}: {len(missing)} blocks never executed, first {missing[0]}")
                self.stopped.add(cell.name)
            else:
                print(f"{cell.name}: every block of {n} executed across {len(kills) + 1} segments "
                      f"({len(executed) - n} executed again after a restart)", flush=True)
        shutil.rmtree(state.parent)
        shutil.rmtree(blocks)

    def kills(self, n):
        if self.args.kills:
            return [int(k) for k in self.args.kills.split(",")]
        return [n // 4, n // 2, 3 * n // 4]

    def run(self, plan):
        a = self.args
        self.start, self.resume = start_of(a.state)
        self.chain, forks, hole = chain(a.blocks, self.start)
        print(f"state at slot {self.start}{' (live checkpoint: --resume)' if self.resume else ''}; "
              f"{len(self.chain)} blocks on its chain without a hole ({forks} fork files passed over"
              f"{f'; hole at slot {hole[0]}, built on {hole[1]}' if hole else ''})", flush=True)
        if len(self.chain) < a.count:
            raise ValueError(f"only {len(self.chain)} blocks on the chain, fewer than --count {a.count}")
        self.mode = copy_mode(a.state, self.out, a.allow_slow_copy)
        work = self.out / "work"
        work.mkdir()
        self.rows = []
        with (self.out / "results.tsv").open("x") as self.tsv, (self.out / "reference.tsv").open("x") as self.ref_file:
            self.writer = csv.writer(self.tsv, delimiter="\t", lineterminator="\n")
            self.writer.writerow(COLUMNS)
            files = {}
            for cell in plan:
                if primed(cell) and cell.name not in self.stopped:
                    files[cell.name] = self.prime(cell, work)
            for rnd in range(1, a.rounds + 1):
                for cell in plan:
                    if cell.kind == "compare" and cell.name not in self.stopped:
                        self.measured(cell, rnd, a.count, work, f"round-{rnd}", files.get(cell.name))
            for cell in plan:
                if cell.name in self.stopped:
                    continue
                if cell.kind == "once":
                    self.measured(cell, 1, a.count, work, "once", files.get(cell.name))
                elif cell.kind == "restart":
                    self.restart(cell, work)
                elif cell.kind == "long":
                    n = min(a.long_count or len(self.chain), len(self.chain))
                    self.measured(cell, 1, n, work, "long", files.get(cell.name))
        summary(self.rows, self.out / "summary.tsv")
        shutil.rmtree(work)
        if self.failed:
            print("STOPPED CELLS:\n  " + "\n  ".join(self.failed), flush=True)
            return 1
        print("every pass MATCH", flush=True)
        return 0


def summary(rows, path):
    by = {}
    for r in rows:
        if r[3] not in ("prime",):
            by.setdefault((r[0], r[1], r[4]), []).append(r)
    with path.open("x") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(["cell", "build", "flags", "passes", "ok", "match", "p50_1_20", "p50_21_100", "p50_all", "p90_all",
                    "p99_all", "cpu_s", "pss_peak_mib"])

        def med(rs, k):
            vals = [float(r[k]) for r in rs if r[k] != ""]
            return f"{statistics.median(vals):.1f}" if vals else ""
        for (cell, build, flags), rs in by.items():
            w.writerow([cell, build, flags, len(rs), sum(r[5] == "ok" for r in rs), sum(int(r[7]) for r in rs),
                        med(rs, 11), med(rs, 14), med(rs, 17), med(rs, 18), med(rs, 19), med(rs, 21), med(rs, 24)])


def advertised(binary, flags):
    usage = subprocess.run([str(binary), "replay", "--help"], capture_output=True, text=True).stdout
    return sorted({f for f in flags if f.startswith("--") and not re.search(r"^\s*" + re.escape(f) + r"\b", usage, re.M)})


def arguments():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--state", type=Path, help="the starting store (run4/state-pre), never written: each pass copies it")
    p.add_argument("--blocks", type=Path, help="the saved blocks (run4/step2/blocks), never written")
    p.add_argument("--binary-a", type=Path, help="build A: make")
    p.add_argument("--binary-b", type=Path, help=f'build B: make LEANC_FLAGS="{LEANC_FLAGS_B}"')
    p.add_argument("--out", type=Path, help="a new directory, on the state's file system (reflink copies)")
    p.add_argument("--cells", default="", help="cell names to run, comma-separated (default: all, in plan order)")
    p.add_argument("--count", type=int, default=1000, help="blocks per compare and once pass (default 1000)")
    p.add_argument("--rounds", type=int, default=3, help="interleaved rounds of the compare cells (default 3)")
    p.add_argument("--prime-count", type=int, help="blocks of a priming pass (default: --count)")
    p.add_argument("--restart-count", type=int, help="blocks of a restart cell (default: --count)")
    p.add_argument("--kills", default="", help="stop points of a restart cell, block numbers, comma-separated (default: quarters)")
    p.add_argument("--long-count", type=int, default=0, help="blocks of a long pass (default 0: the whole chain)")
    p.add_argument("--save-every", type=int, default=100, help="the saves of cells 11-0 and 11 (default 100)")
    p.add_argument("--sample-every", type=float, default=30, help="seconds between memory samples (default 30)")
    p.add_argument("--timeout-base", type=int, default=600, help="seconds every pass may take, plus ... (default 600)")
    p.add_argument("--timeout-ms-per-block", type=int, default=600, help="... this many ms a block (default 600)")
    p.add_argument("--allow-slow-copy", action="store_true", help="full state copies where reflinks fail (dev box)")
    p.add_argument("--plan", action="store_true", help="print the cells and passes, run nothing")
    args = p.parse_args()
    args.prime_count = args.prime_count or args.count
    args.restart_count = args.restart_count or args.count
    if not args.plan and None in (args.state, args.blocks, args.binary_a, args.binary_b, args.out):
        p.error("--state, --blocks, --binary-a, --binary-b and --out are required")
    if min(args.count, args.rounds, args.prime_count, args.restart_count) < 1 or args.sample_every <= 0:
        p.error("counts, rounds and the sample interval must be positive")
    return args


def select(args):
    plan = cells(args.save_every)
    if args.cells:
        wanted = args.cells.split(",")
        unknown = set(wanted) - {c.name for c in plan}
        if unknown:
            raise ValueError(f"unknown cells: {' '.join(sorted(unknown))}")
        plan = [c for c in plan if c.name in wanted]
    return plan


def print_plan(args, plan):
    print(f"baseline: {shlex.join(BASELINE)}")
    for c in plan:
        passes = {"compare": f"{args.rounds} x {args.count} blocks, interleaved", "once": f"1 x {args.count} blocks",
                  "restart": f"{args.restart_count} blocks with --live, SIGTERM at {args.kills or 'quarters'}, restarted",
                  "long": f"{args.long_count or 'the whole chain'} blocks, memory every {args.sample_every:g} s"}[c.kind]
        print(f"cell {c.name:5} build {c.build}  {shlex.join(c.flags) or '(baseline)':70} {passes}"
              f"{f'; primed by {args.prime_count} blocks' if primed(c) else ''}  [{c.question}]")


def main():
    args = arguments()
    plan = select(args)
    if args.plan:
        print_plan(args, plan)
        return 0
    if {n for _, n in socket.if_nameindex()} != {"lo"}:
        # (again, in a network namespace holding only loopback; the paths given are taken from the same directory)
        try:
            return offline([sys.executable, str(Path(__file__).resolve()), *sys.argv[1:]]).returncode
        except subprocess.CalledProcessError as error:
            return error.returncode
    args.out = args.out.resolve()
    args.out.mkdir(parents=True, exist_ok=True)
    if any(args.out.iterdir()):
        raise ValueError(f"{args.out} is not empty")
    for build in ("A", "B"):
        binary = getattr(args, f"binary_{build.lower()}").resolve(strict=True)
        setattr(args, f"binary_{build.lower()}", binary)
        missing = advertised(binary, BASELINE + [f for c in plan if c.build == build for f in c.flags] + ["--live", "--resume"])
        if missing:
            raise ValueError(f"build {build} ({binary}) does not advertise {' '.join(missing)}")
    args.state, args.blocks = args.state.resolve(strict=True), args.blocks.resolve(strict=True)
    print_plan(args, plan)
    return Bed(args).run(plan)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"bed1b: {error}")
