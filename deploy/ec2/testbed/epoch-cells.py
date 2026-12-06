#!/usr/bin/env python3
"""Run the epoch cells (epoch-cells.tsv) on the offline test bed: an epoch's turn and its payout, replayed from a
checkpoint just before the boundary, one factor at a time. See README.md beside this file."""

import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import signal
import socket
import statistics
import subprocess
import sys
import tempfile
import threading
import time

HERE = Path(__file__).resolve().parent
EC2 = HERE.parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(EC2))
try:
    from testbed import offline, copy_mode  # #278: the loopback-only namespace, the reflink probe
    from testbed_replay import measure      # #278: one replay under replay-cpu.py, its results.tsv row
except ImportError as error:
    sys.exit(f"epoch-cells: needs deploy/ec2/testbed.py and testbed_replay.py (#278): {error}")

BOUNDARY = 478224000  # epoch 1107's first slot, run 4's turn ("new bank 80961 ms")
COLUMNS = ["cell", "flags", "status", "blocks", "match", "p50_ms", "p90_ms", "p99_ms",
           "timing_ms", "interval_phases_ms", "max_rss_kib", "processes", "first_slot", "last_slot"]
EPOCH_COLUMNS = ["cell", "name", "round", "kind", "args", "status", "cold", "seconds",
                 "turn_slot", "turn_ms", "turn_new_bank_ms", "turn_timing", "started_ms",
                 "payout_blocks", "payout_of", "pay_ms_p50", "pay_ms_max",
                 "new_bank_p50", "new_bank_p90", "new_bank_max", "lattice_p50", "lattice_p90", "lattice_max",
                 "hashed_end_p50", "hashed_end_p90", "hashed_end_max", "sent_blocks", "counted_here",
                 "main_vmhwm_kib", "other_vmhwm_max_kib", "vmhwm_sum_kib", "processes", "leftover",
                 "rewards_sha256", "stakes_sha256", "turn_bin_sha256", "final_hash",
                 "executed", "last_slot", "slots_sha256", "mem_samples", "mem_main_rss_end_kib", "mem_main_gb_per_h",
                 "mem_main_mb_per_1000_blocks", "mem_sum_rss_end_kib", "mem_sum_pss_end_kib",
                 "mem_sum_pss_mb_per_1000_blocks", "mem_cache_mb_end", "mem_cache_accounts_end"]
SLOT_FILE = re.compile(r"(0|[1-9][0-9]*)\.block")


def arguments():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="""Examples:
  deploy/ec2/testbed/epoch-cells.py --dry-run
  deploy/ec2/testbed/epoch-cells.py --input /data/run4 --out /data/epoch-1107""")
    p.add_argument("--input", type=Path, help="staged run directory: state-pre/, step2/blocks/ (state-final/ optional)")
    p.add_argument("--out", type=Path, help="new directory for this run's results")
    p.add_argument("--binary", type=Path, default=ROOT / "build/leansol")
    p.add_argument("--cells", type=Path, default=HERE / "epoch-cells.tsv")
    p.add_argument("--only", help="comma-separated cell names to run (default: all)")
    p.add_argument("--boundary", type=int, default=BOUNDARY, help="the epoch's first slot (default %(default)s)")
    p.add_argument("--before", type=int, default=32, help="the checkpoint: the state saved at the boundary less this many slots")
    p.add_argument("--after", type=int, default=1000, help="blocks replayed from the boundary on: the payout's and some more")
    p.add_argument("--checkpoint", type=Path, help="a checkpoint an earlier run made (OUT/checkpoint): no prep")
    p.add_argument("--no-checkpoint", action="store_true", help="cells start from state-pre itself (a small store)")
    p.add_argument("--base", default="", help="options added to every replay cell, e.g. '--signatures 0' for a ledger "
                   "the bench made")
    p.add_argument("--timeout", type=int, default=5400, help="seconds a cell may take")
    p.add_argument("--prep-timeout", type=int, default=10800, help="seconds the checkpoint may take")
    p.add_argument("--prep-stall", type=int, default=900, help="seconds the checkpoint may go without executing a block")
    p.add_argument("--fallback-factor", type=int, default=4, help="without a checkpoint (the prep failed), each cell "
                   "may take this many times --timeout")
    p.add_argument("--memory-timeout", type=int, default=28800, help="seconds a memory cell may take (the whole range)")
    p.add_argument("--sample-every", type=int, default=30, help="seconds between a memory cell's samples")
    p.add_argument("--warm", action="store_true", help="do not drop the page cache before each cell")
    p.add_argument("--allow-slow-copy", action="store_true", help="full state copies if reflink fails")
    p.add_argument("--dry-run", action="store_true", help="print the plan and the commands; run nothing")
    args = p.parse_args()
    if not args.dry_run and (args.input is None or args.out is None):
        p.error("--input and --out are required (or --dry-run)")
    if args.checkpoint and args.no_checkpoint:
        p.error("--checkpoint and --no-checkpoint exclude each other")
    return args


def read_cells(path, only):
    cells = []
    for line in path.read_text().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        name, kind, rounds, needs, cargs, what = line.split("\t")
        if kind not in ("replay", "turn", "memory") or not re.fullmatch(r"[a-z0-9-]+", name):
            raise ValueError(f"{path}: bad cell {line!r}")
        cells.append(dict(name=name, kind=kind, rounds=int(rounds), needs=needs, args=shlex.split(cargs), what=what))
    if only:
        wanted = set(only.split(","))
        unknown = wanted - {c["name"] for c in cells}
        if unknown:
            raise ValueError(f"no such cells: {' '.join(sorted(unknown))}")
        cells = [c for c in cells if c["name"] in wanted]
    return cells


def schedule(cells):
    """Rounds interleave: every cell's first round, then every second round, ...; the memory cells (hours each)
    come last."""
    out = []
    for r in range(max((c["rounds"] for c in cells), default=0)):
        out += [(c, r + 1) for c in cells if c["rounds"] > r]
    return [x for x in out if x[0]["kind"] != "memory"] + [x for x in out if x[0]["kind"] == "memory"]


def replay_options(binary):
    text = subprocess.run([str(binary), "replay", "--help"], capture_output=True, text=True).stdout
    return set(re.findall(r"^\s+(--[a-z0-9-]+)", text, re.M))


def bench_takes_workers():
    source = ROOT / "deploy/ec2/bench/epoch_turn.lean"
    return source.is_file() and "WORKERS" in source.read_text()


def available(cell, options):
    if cell["needs"] == "-":
        return True
    if cell["needs"] == "WORKERS":
        return bench_takes_workers()
    return cell["needs"] in options


def bank_slot(state):
    bank = state / "live/bank.bin"
    if not bank.is_file():
        return None
    return int.from_bytes(bank.read_bytes()[8:16], "little")


def link_blocks(source, dest, low, high):
    """Hard links in dest to the saved blocks of slots low < s < high (a replay with --live deletes those its
    state passes; a link leaves the run's own)."""
    dest.mkdir()
    n = 0
    for p in (source / "step2/blocks").iterdir():
        m = SLOT_FILE.fullmatch(p.name)
        if m and low < int(m[1]) < high:
            try:
                os.link(p, dest / p.name)
            except OSError:
                shutil.copy2(p, dest / p.name)
            n += 1
    return n


def say(*words):
    print(time.strftime("%H:%M:%S"), *words, flush=True)


def drop_cache():
    subprocess.run(["sync"], check=False)
    if os.geteuid() == 0:
        Path("/proc/sys/vm/drop_caches").write_text("3\n")
        return True
    return subprocess.run(["sudo", "-n", "sh", "-c", "echo 3 > /proc/sys/vm/drop_caches"],
                          capture_output=True).returncode == 0


def ours(exes):
    """Running processes whose executable is one of exes, by pid."""
    found = {}
    for d in Path("/proc").iterdir():
        if d.name.isdigit():
            try:
                exe = os.readlink(d / "exe")
            except OSError:
                continue
            if exe in exes:
                found[int(d.name)] = exe
    return found


def proc_field(pid, name):
    try:
        for line in Path(f"/proc/{pid}/status").read_text().splitlines():
            if line.startswith(name + ":"):
                return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return None


class Watch:
    """While a cell runs: past its timeout, kill it; once the measured process has exited, any process of ours
    left after a grace period is a leftover (replay-cpu.py would wait for it for ever): noted, and killed."""

    def __init__(self, marker, exes, before, timeout, grace=60):
        self.marker, self.exes, self.before, self.timeout, self.grace = marker, exes, before, timeout, grace
        self.leftover, self.timed_out, self.done = {}, False, threading.Event()
        self.thread = threading.Thread(target=self.run, daemon=True)

    def tracer(self):
        for d in Path("/proc").iterdir():
            if d.name.isdigit():
                try:
                    if self.marker in (d / "cmdline").read_bytes():
                        return int(d.name)
                except OSError:
                    pass
        return None

    def run(self):
        start = time.monotonic()
        root, gone_at = None, None
        while not self.done.wait(2):
            tracer = self.tracer()
            if tracer is None:
                continue
            if root is None:
                kids = [p for p in ours(self.exes) if proc_field(p, "PPid") == str(tracer)]
                root = kids[0] if kids else None
            alive = root is not None and (proc_field(root, "State") or "Z").split()[0] not in ("Z", "X")
            if time.monotonic() - start > self.timeout:
                self.timed_out = True
                for pid in ours(self.exes):
                    if pid not in self.before:
                        os.kill(pid, signal.SIGKILL)
                continue
            if root is not None and not alive:
                gone_at = gone_at or time.monotonic()
                if time.monotonic() - gone_at > self.grace:
                    for pid, exe in ours(self.exes).items():
                        if pid not in self.before and pid not in self.leftover:
                            self.leftover[pid] = Path(f"/proc/{pid}/cmdline").read_bytes().replace(b"\0", b" ")[:200].decode(errors="replace")
                            os.kill(pid, signal.SIGKILL)

    def __enter__(self):
        self.thread.start()
        return self

    def __exit__(self, *exc):
        self.done.set()
        self.thread.join()
        for pid in ours(self.exes):
            if pid not in self.before:
                try:
                    self.leftover[pid] = Path(f"/proc/{pid}/cmdline").read_bytes().replace(b"\0", b" ")[:200].decode(errors="replace")
                    os.kill(pid, signal.SIGKILL)
                except OSError:
                    pass


def pct(values, p):
    if not values:
        return ""
    values = sorted(values)
    return values[max(0, (len(values) * p + 99) // 100 - 1)]


def sha(path):
    if not path.is_file():
        return ""
    return hashlib.sha256(path.read_bytes()).hexdigest()[:16]


def processes(cpu):
    if not cpu.is_file():
        return "", "", "", ""
    rows = list(csv.DictReader(cpu.open(), delimiter="\t"))
    if not rows:
        return "", "", "", ""
    pids = {r["pid"] for r in rows}
    main = [r for r in rows if r["ppid"] not in pids]  # the measured process: its parent is the tracer
    others = [int(r["max_rss_kib"]) for r in rows if r not in main]
    return (max((int(r["max_rss_kib"]) for r in main), default=""), max(others, default=""),
            sum(int(r["max_rss_kib"]) for r in rows), len(rows))


def epoch_metrics(log, boundary):
    """The turn and the payout, from a replay's log (`--timing`)."""
    m = dict(turn_slot="", turn_ms="", turn_new_bank_ms="", turn_timing="", started_ms="", payout_of="")
    pay, payms, nb, lat, hashed, sent, here = set(), [], {}, {}, {}, 0, 0
    for line in log.open(errors="replace"):
        if f := re.match(r"slot (\d+): epoch \d+ begins at block height \d+: its stake rewards worked out in (\d+) ms", line):
            m["turn_slot"], m["turn_ms"] = int(f[1]), int(f[2])
        elif f := re.match(r"slot (\d+): stake rewards of epoch \d+, block \d+ of (\d+): \d+ accounts paid in (\d+) ms", line):
            pay.add(int(f[1]))
            m["payout_of"] = int(f[2])
            payms.append(int(f[3]))
        elif f := re.match(r"timing: slot (\d+): new bank (\d+) ms.*lattice hash (\d+) ms", line):
            nb[int(f[1])], lat[int(f[1])] = int(f[2]), int(f[3])
        elif f := re.match(r"timing: slot (\d+): footer.* (\d+) hashed at the end", line):
            hashed[int(f[1])] = int(f[2])
        elif f := re.match(r"timing: slot (\d+): (epoch turn .*)$", line):
            m["turn_timing"] = f[2].strip()
            if g := re.search(r"started in (\d+) ms", line):
                m["started_ms"] = int(g[1])
        elif f := re.match(r"timing: slot \d+: the payout's (\d+) changes sent to \d+ workers .*\((\d+) counted here\)", line):
            sent += 1
            here += int(f[2])
    if m["turn_slot"] != "":
        m["turn_new_bank_ms"] = nb.get(m["turn_slot"], "")
    m.update(payout_blocks=len(pay), pay_ms_p50=pct(payms, 50), pay_ms_max=max(payms, default=""),
             sent_blocks=sent, counted_here=here)
    for key, d in (("new_bank", nb), ("lattice", lat), ("hashed_end", hashed)):
        values = [d[s] for s in pay if s in d]
        m[f"{key}_p50"], m[f"{key}_p90"], m[f"{key}_max"] = pct(values, 50), pct(values, 90), max(values, default="")
    return m


def turn_metrics(log):
    m = dict(turn_timing="", started_ms="", turn_ms="")
    for line in log.open(errors="replace"):
        if f := re.match(r"timing: slot \d+: (epoch turn .*)$", line):
            m["turn_timing"] = f[1].strip()
            if g := re.search(r"started in (\d+) ms", line):
                m["started_ms"] = int(g[1])
        elif f := re.match(r"turn: epoch \d+: .* the turn worked out in (\d+) ms", line):
            m["turn_ms"] = int(f[1])
    return m


def run_turn(bench, state, cell, cargs, exes, timeout):
    """The bench's turn, under replay-cpu.py (per-process accounting), killed past timeout."""
    ballast, workers = cargs
    out = cell / "turn-out"
    cmd = [sys.executable, str(EC2 / "replay-cpu.py"), str(cell / "cpu.tsv"), "--",
           str(bench), str(state), str(out), "turn", ballast, workers]
    with (cell / "turn.log").open("x") as log:
        proc = subprocess.Popen(cmd, stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
        try:
            rc = proc.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
            rc = "timeout"
    digest = sha(out / "turn.bin")
    shutil.rmtree(out, ignore_errors=True)
    return rc, digest


DETAIL = re.compile(r"^slot (\d+): \d+ transactions \(\d+ failed\), .* · \d+ ms$")
VERDICT = re.compile(r"^\s*the block's (\S+)\s+(MATCH|\(differs\))(?=\s|$)")
CACHE = re.compile(r"the cache holds (\d+) accounts, (\d+) MB of \d+")
RAN_OUT = re.compile(r"^leansol replay: no block is saved for the slots after (\d+)")


def kib(pid, field):
    v = proc_field(pid, field)
    return int(v.split()[0]) if v else 0


def pss(pid):
    try:
        for line in Path(f"/proc/{pid}/smaps_rollup").read_text().splitlines():
            if line.startswith("Pss:"):
                return int(line.split()[1])
    except OSError:
        pass
    return 0


def slope(xs, ys):
    """Least squares: how much y grows per unit of x (over the samples after the first fifth: the start's loading
    and the cache's first filling left out)."""
    k = len(xs) // 5
    xs, ys = xs[k:], ys[k:]
    if len(xs) < 2 or max(xs) == min(xs):
        return ""
    mx, my = statistics.fmean(xs), statistics.fmean(ys)
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)


def run_memory(args, state, blocks, count, resume, flags, cell, exes, timeout, name):
    """One replay over the whole range (`--timing`, under replay-cpu.py for VmHWM at the end), its memory sampled
    every --sample-every seconds into memory-NAME.tsv: the measured process's RSS and VmHWM, the sum over every
    process of the binary (RSS, and PSS, which counts a page shared after a fork once), the account cache's size
    from the last `timing:` line that says it. The run ends where the saved blocks do."""
    argv = [str(args.binary), "replay", "--state", str(state), "--blocks", str(blocks), "--count", str(count),
            "--timing"] + (["--resume"] if resume else []) + flags
    cmd = [sys.executable, str(EC2 / "replay-cpu.py"), str(cell / "cpu.tsv"), "--", *argv]
    seen = dict(slot="", executed=0, cache_accounts="", cache_mb="")
    samples = []
    done = threading.Event()
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace",
                            start_new_session=True)
    start = time.monotonic()
    state_ = dict(timed_out=False)

    def sample():
        with (cell / f"memory-{name}.tsv").open("x") as f:
            out = csv.writer(f, delimiter="\t", lineterminator="\n")
            out.writerow(["seconds", "slot", "executed", "main_rss_kib", "main_hwm_kib", "sum_rss_kib", "sum_pss_kib",
                          "processes", "cache_accounts", "cache_mb"])
            while not done.wait(args.sample_every):
                pids = [p for p in ours(exes)]
                roots = [p for p in pids if proc_field(p, "PPid") == str(proc.pid)]
                if not roots:
                    continue
                row = [round(time.monotonic() - start), seen["slot"], seen["executed"], kib(roots[0], "VmRSS"),
                       kib(roots[0], "VmHWM"), sum(kib(p, "VmRSS") for p in pids), sum(pss(p) for p in pids),
                       len(pids), seen["cache_accounts"], seen["cache_mb"]]
                samples.append(row)
                out.writerow(row)
                f.flush()
                if time.monotonic() - start > timeout and not state_["timed_out"]:
                    state_["timed_out"] = True
                    proc.send_signal(signal.SIGTERM)  # replay-cpu.py stops the replay, then writes cpu.tsv

    thread = threading.Thread(target=sample, daemon=True)
    thread.start()
    slots, matches, final_hash, problem, ran_out = [], 0, "", "", None
    with (cell / "replay.log").open("x") as log:
        for line in proc.stdout:
            log.write(line)
            if found := DETAIL.match(line):
                slots.append(int(found[1]))
                seen["slot"], seen["executed"] = int(found[1]), len(slots)
            elif found := VERDICT.match(line):
                if found[2] == "(differs)" and not problem:
                    problem = f"bank hash differs at slot {slots[-1] if slots else '?'}"
                    proc.send_signal(signal.SIGUSR1)
                elif found[2] == "MATCH":
                    matches += 1
                    final_hash = found[1]
            elif found := RAN_OUT.match(line):
                ran_out = int(found[1])
            elif found := CACHE.search(line):
                seen["cache_accounts"], seen["cache_mb"] = int(found[1]), int(found[2])
            elif line.startswith("leansol replay: ") and not problem:
                problem = line.strip()
    rc = proc.wait()
    done.set()
    thread.join()
    last = max((int(p.name.split(".")[0]) for p in blocks.iterdir() if SLOT_FILE.fullmatch(p.name)), default=0)
    if state_["timed_out"]:
        problem = f"timeout after {timeout} s"
    elif not problem and not (rc == 0 or (ran_out is not None and ran_out + 64 >= last)):
        problem = f"replay exit {rc}" + (f", out of blocks at slot {ran_out} of {last}" if ran_out is not None else "")
    if not problem and (not slots or matches != len(slots)):
        problem = "a block without its MATCH"
    t = [r[0] for r in samples]
    n = [r[2] for r in samples]
    main = [r[3] for r in samples]
    total_pss = [r[6] for r in samples]
    g_h = slope(t, main)
    mb_k = slope(n, main)
    pss_k = slope(n, total_pss)
    end = samples[-1] if samples else [""] * 10
    return problem or "ok", dict(
        executed=len(slots), last_slot=slots[-1] if slots else "", final_hash=final_hash,
        slots_sha256=hashlib.sha256(" ".join(map(str, slots)).encode()).hexdigest()[:16], mem_samples=len(samples),
        mem_main_rss_end_kib=end[3], mem_main_gb_per_h=round(g_h * 3600 / 1048576, 3) if g_h != "" else "",
        mem_main_mb_per_1000_blocks=round(mb_k * 1000 / 1024, 1) if mb_k != "" else "",
        mem_sum_rss_end_kib=end[5], mem_sum_pss_end_kib=end[6],
        mem_sum_pss_mb_per_1000_blocks=round(pss_k * 1000 / 1024, 1) if pss_k != "" else "",
        mem_cache_mb_end=seen["cache_mb"], mem_cache_accounts_end=seen["cache_accounts"])


def prep(args, source, out, mode):
    """The checkpoint: state-pre copied, then `replay --live --until` over the saved blocks to just before the
    boundary (no node: --fetchers 0, --node on a closed port of 127.0.0.1)."""
    ck = out / "checkpoint"
    until = args.boundary - args.before
    subprocess.run(["cp", "-aL", mode, "--", str(source / "state-pre"), str(ck)], check=True)
    low = bank_slot(ck) or 0
    blocks = out / "prep-blocks"
    n = link_blocks(source, blocks, low, args.boundary)
    cmd = [str(args.binary), "replay", "--state", str(ck), "--blocks", str(blocks), "--live", "--fetchers", "0",
           "--node", "127.0.0.1:9", "--workers", "7", "--until", str(until)]
    say(f"prep: {n} blocks after slot {low}; {shlex.join(cmd)}")
    started = time.monotonic()
    executed, moved = 0, started
    with (out / "prep.log").open("x") as log:
        proc = subprocess.Popen(cmd, stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
        while proc.poll() is None:
            time.sleep(5)
            now = time.monotonic()
            total = sum(int(m[1]) for m in re.finditer(r"^phases\s+\d+ ms, \d+ blocks final, (\d+) executed",
                                                        (out / "prep.log").read_text(errors="replace"), re.M))
            if total > executed:
                executed, moved = total, now
            why = (f"no checkpoint within {args.prep_timeout} s" if now - started > args.prep_timeout else
                   f"no block executed in {args.prep_stall} s" if now - moved > args.prep_stall else "")
            if why:
                os.killpg(proc.pid, signal.SIGTERM)  # stops between blocks
                try:
                    proc.wait(timeout=600)
                except subprocess.TimeoutExpired:
                    os.killpg(proc.pid, signal.SIGKILL)
                    proc.wait()
                shutil.rmtree(blocks, ignore_errors=True)
                raise ValueError(f"prep: {why}, {executed} executed (see {out / 'prep.log'})")
        rc = proc.returncode
    shutil.rmtree(blocks, ignore_errors=True)
    saved = bank_slot(ck)
    if rc != 0 or saved is None:
        raise ValueError(f"prep: exit {rc}, no state saved (see {out / 'prep.log'})")
    if not until <= saved < args.boundary:
        raise ValueError(f"prep: the state saved is of slot {saved}, not in [{until}, {args.boundary})")
    say(f"prep: checkpoint at slot {saved} in {time.monotonic() - started:.0f} s")
    return ck


def staged(job):
    args = argparse.Namespace(**job["args"])
    for key in ("input", "out", "binary", "checkpoint"):
        if getattr(args, key) is not None:
            setattr(args, key, Path(getattr(args, key)))
    if {name for _, name in socket.if_nameindex()} != {"lo"}:
        raise ValueError("needs a network namespace holding only loopback")
    source, out = args.input, args.out
    exes = {str(args.binary)}
    mode = copy_mode(source / "state-pre", out, args.allow_slow_copy)
    timeout = args.timeout
    if not any(c["kind"] == "replay" for c, _ in job["plan"]):
        start = source / "state-pre"
    elif args.no_checkpoint:
        start = source / "state-pre"
    elif args.checkpoint:
        start = args.checkpoint
    else:
        try:
            start = prep(args, source, out, mode)
        except ValueError as error:
            # (the cells still run, each from state-pre over every block before the boundary: longer, the same data)
            timeout = args.timeout * args.fallback_factor
            say(f"{error}; the cells start from state-pre instead, each allowed {timeout} s")
            shutil.rmtree(out / "checkpoint", ignore_errors=True)
            start = source / "state-pre"
    low = bank_slot(start)
    resume = low is not None
    if low is None:
        low = json.loads((start / "state.json").read_text()).get("slot", 0) if (start / "state.json").is_file() else 0
    blocks = out / "blocks"
    have = link_blocks(source, blocks, low, 2 ** 64)
    ahead = sum(1 for p in blocks.iterdir() if SLOT_FILE.fullmatch(p.name) and int(p.name.split(".")[0]) < args.boundary)
    count = min(ahead + args.after, have)
    say(f"cells: from slot {low} ({'checkpoint, --resume' if resume else 'the store as loaded'}), {count} blocks "
        f"({ahead} before the boundary, {have} saved)")
    # (the memory cells: from state-pre, over every saved block after it)
    pre = source / "state-pre"
    pre_slot = bank_slot(pre)
    pre_resume = pre_slot is not None
    if pre_slot is None:
        pre_slot = json.loads((pre / "state.json").read_text()).get("slot", 0) if (pre / "state.json").is_file() else 0
    all_blocks, all_count = None, 0
    if any(c["kind"] == "memory" for c, _ in job["plan"]):
        all_blocks = out / "blocks-all"
        all_count = link_blocks(source, all_blocks, pre_slot, 2 ** 64)
        say(f"memory cells: from state-pre (slot {pre_slot}), over {all_count} saved blocks")
    memory_ref = None
    bench = None
    if any(c["kind"] == "turn" for c, _ in job["plan"]):
        bench = out / "epoch_turn"
        r = subprocess.run([str(ROOT / "build/leanc"), "-I", "rt", "-I", "lib", "-I", "client", "-o", str(bench),
                            "deploy/ec2/bench/epoch_turn.lean"], cwd=ROOT, capture_output=True, text=True)
        if r.returncode != 0:
            raise ValueError(f"epoch_turn does not build: {(r.stdout + r.stderr)[-400:]}")
        exes.add(str(bench))
    final = source / "state-final/replay"
    reference = dict(rewards=sha(final / "rewards.bin"))
    expected = expected_hash = None
    turn_digest = None
    with (out / "results.tsv").open("x") as tsv, (out / "epoch.tsv").open("x") as etsv:
        w, e = csv.writer(tsv, delimiter="\t", lineterminator="\n"), csv.writer(etsv, delimiter="\t", lineterminator="\n")
        w.writerow(COLUMNS)
        e.writerow(EPOCH_COLUMNS)
        for number, (c, rnd) in enumerate(job["plan"], start=1):
            cell = out / f"cell-{number:04d}-{c['name']}-r{rnd}"
            cell.mkdir()
            cold = False if args.warm else drop_cache()
            before = ours(exes)
            started = time.monotonic()
            row = dict(cell=number, name=c["name"], round=rnd, kind=c["kind"], args=shlex.join(c["args"]), cold=cold)
            if c["kind"] == "replay":
                flags = c["args"] + shlex.split(args.base)
                with tempfile.TemporaryDirectory(prefix="work-", dir=out) as work:
                    state = Path(work) / "state"
                    subprocess.run(["cp", "-aL", mode, "--", str(start), str(state)], check=True)
                    with Watch(str(cell / "cpu.tsv").encode(), exes, before, timeout) as watch:
                        r, slots, final_hash = measure(args.binary, state, blocks, count, resume, flags, cell, number,
                                                       expected_slots=expected, expected_hash=expected_hash)
                    stakes = sorted((state / "replay").glob("stakes-*.bin"))
                    row.update(rewards_sha256=sha(state / "replay/rewards.bin"),
                               stakes_sha256=sha(stakes[-1]) if stakes else "")
                w.writerow(r)
                tsv.flush()
                status = r[2]
                row.update(epoch_metrics(cell / "replay.log", args.boundary), final_hash=final_hash)
                if status == "ok" and row["turn_slot"] == "":
                    status = "no turn in the range"
                elif status == "ok" and row["payout_of"] != "" and row["payout_blocks"] != row["payout_of"]:
                    status = f"payout incomplete: {row['payout_blocks']} of {row['payout_of']} blocks"
                elif status == "ok" and reference["rewards"] and row["rewards_sha256"] != reference["rewards"]:
                    status = "rewards.bin differs from state-final's"
                if status == "ok" and expected is None:
                    expected, expected_hash = slots, final_hash
                    reference.setdefault("stakes", row["stakes_sha256"])
                    reference["rewards"] = reference["rewards"] or row["rewards_sha256"]
                elif status == "ok" and row["stakes_sha256"] != reference.get("stakes"):
                    status = "next epoch's stakes differ from the first cell's"
            elif c["kind"] == "memory":
                flags = c["args"] + shlex.split(args.base)
                with tempfile.TemporaryDirectory(prefix="work-", dir=out) as work:
                    state = Path(work) / "state"
                    subprocess.run(["cp", "-aL", mode, "--", str(pre), str(state)], check=True)
                    with Watch(str(cell / "cpu.tsv").encode(), exes, before, args.memory_timeout + 600) as watch:
                        status, m = run_memory(args, state, all_blocks, all_count, pre_resume, flags, cell, exes,
                                               args.memory_timeout, c["name"])
                row.update(epoch_metrics(cell / "replay.log", args.boundary), **m)
                if status == "ok":
                    mine = (m["slots_sha256"], m["final_hash"])
                    memory_ref = memory_ref or mine
                    if mine != memory_ref:
                        status = "slots or last bank hash differ from the first memory cell's"
            else:
                if bench is None:
                    raise ValueError("no bench")
                with Watch(str(cell / "cpu.tsv").encode(), exes, before, timeout) as watch:
                    rc, digest = run_turn(bench, source / "state-pre", cell, c["args"], exes, timeout)
                row.update(turn_metrics(cell / "turn.log"), turn_bin_sha256=digest)
                status = "ok" if rc == 0 and digest else f"bench exit {rc}"
                if status == "ok":
                    turn_digest = turn_digest or digest
                    if digest != turn_digest:
                        status = "turn.bin differs from the first turn cell's"
            main, other, total, nproc = processes(cell / "cpu.tsv")
            if watch.timed_out:
                status = f"timeout after {timeout} s"
            if watch.leftover:
                status = status if status != "ok" else "leftover processes"
                (cell / "leftover.txt").write_text("".join(f"{p} {c}\n" for p, c in watch.leftover.items()))
            row.update(status=status, seconds=round(time.monotonic() - started), main_vmhwm_kib=main,
                       other_vmhwm_max_kib=other, vmhwm_sum_kib=total, processes=nproc, leftover=len(watch.leftover))
            e.writerow([row.get(k, "") for k in EPOCH_COLUMNS])
            etsv.flush()
            say(f"cell {number} {c['name']} r{rnd}: {status}, {row['seconds']} s; turn {row.get('turn_ms', '')} ms "
                f"(started {row.get('started_ms', '')} ms); payout {row.get('payout_blocks', '')} blocks, lattice p50 "
                f"{row.get('lattice_p50', '')} ms, hashed at the end p50 {row.get('hashed_end_p50', '')}; main VmHWM "
                f"{main} KiB, {nproc} processes, {len(watch.leftover)} left over"
                + (f"; {row.get('executed')} blocks to slot {row.get('last_slot')}, main RSS {row.get('mem_main_rss_end_kib')} "
                   f"KiB at the end, growing {row.get('mem_main_gb_per_h')} GB/h, {row.get('mem_main_mb_per_1000_blocks')} "
                   f"MB per 1000 blocks; cache {row.get('mem_cache_mb_end')} MB" if c["kind"] == "memory" else ""))
    say("EPOCH-CELLS-END")


def main():
    if sys.argv[1:] == ["--run-staged"]:
        staged(json.load(sys.stdin))
        return
    args = arguments()
    binary = args.binary.resolve(strict=True)
    cells = read_cells(args.cells, args.only)
    options = replay_options(binary)
    plan = []
    for c, rnd in schedule(cells):
        if available(c, options):
            plan.append((c, rnd))
        elif rnd == 1:
            print(f"SKIP {c['name']}: {c['needs']} absent from this build", file=sys.stderr)
    for number, (c, rnd) in enumerate(plan, start=1):
        line = (f"leansol replay --resume --count N --timing {shlex.join(c['args'] + shlex.split(args.base))}"
                if c["kind"] == "replay" else
                f"leansol replay (from state-pre, every saved block) --timing {shlex.join(c['args'] + shlex.split(args.base))}"
                f"; memory every {args.sample_every} s" if c["kind"] == "memory" else
                f"epoch_turn STATE-PRE OUT turn {shlex.join(c['args'])}")
        print(f"cell {number:2} {c['name']:<13} r{rnd}  {line}")
    if args.dry_run:
        return
    out = args.out.resolve()
    source = args.input.resolve(strict=True)
    if out == source or source in out.parents:
        raise ValueError("use an output directory outside the input")
    out.mkdir(parents=True)
    settings = {k: (str(v) if isinstance(v, Path) else v) for k, v in vars(args).items()}
    settings.update(input=str(source), out=str(out), binary=str(binary),
                    checkpoint=str(args.checkpoint.resolve(strict=True)) if args.checkpoint else None)
    sys.stdout.flush()
    offline([sys.executable, str(Path(__file__).resolve()), "--run-staged"], input=json.dumps(dict(args=settings, plan=plan)))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"epoch-cells: {error}")
