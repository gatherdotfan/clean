#!/bin/sh
# Summarize the existing step-2 logs. Safe to run while the watcher is writing.
exec python3 - "$@" <<'PY'
import argparse
from collections import deque
from dataclasses import dataclass
from datetime import datetime
import os
from pathlib import Path
import re
import sys
from typing import Optional


def lines(path):
    """Only complete log lines: a writer may still be appending the last one."""
    try:
        with path.open(encoding="utf-8", errors="replace") as stream:
            for line in stream:
                if line.endswith("\n"):
                    yield line.rstrip("\r\n")
    except FileNotFoundError:
        return


def kind(line):
    return re.sub(r"[0-9]+", "N", line)[:45]


phases = re.compile(
    r"^timing: slot (\d+): new bank \d+ ms, accounts read (\d+) ms, "
    r"transactions run (\d+) ms, changes kept (\d+) ms, footer and closing (\d+) ms, lattice hash (\d+) ms$"
)
details = re.compile(
    r"^(?:timing: )?slot (\d+): (\d+) transactions \(\d+ failed\), \d+ signatures, "
    r"([\d,]+) compute units, (\d+) accounts changed\b"
)
elapsed_total = re.compile(r" · (\d+) ms$")
progress = re.compile(
    r"^slot \d+: \d+ blocks (?:executed, .*?|made final in the last \d+ s, none now) · (\d+) slots behind$"
)
footer = re.compile(r"^timing: slot \d+: footer worked out ahead (yes|no)\b")


def distribution(name, values):
    """Nearest rank selects the ceil(percent * sample count / 100)-th ordered observation."""
    values = sorted(values)
    if not values:
        print(f"  {name}: n/a")
        return
    ranks = [f"p{p}={values[(p * len(values) + 99) // 100 - 1]}" for p in (50, 90, 99)]
    print(f"  {name}: {' '.join(ranks)} max={values[-1]}")


@dataclass
class TimedBlock:
    slot: int
    read: int
    total: int
    counts: tuple = ("n/a",) * 3
    estimated: bool = True
    peak_lag: Optional[int] = None


def replay_report(path, limit, baseline):
    recent = deque(maxlen=limit)
    max_lag = None
    footer_no = footer_reports = 0
    unusual = set()
    for line in lines(path):
        shape = kind(line)
        if shape.strip() and shape not in baseline:
            unusual.add(shape)
        match = phases.match(line)
        if match:
            slot, read, run, keep, close, lattice = map(int, match.groups())
            # RunReplay includes new bank in accounts read.
            recent.append(TimedBlock(slot, read, read + run + keep + close + lattice))
            continue
        match = details.match(line)
        if match and recent and int(match[1]) == recent[-1].slot:
            # Replay prints the transaction summary after the timing for this block.
            # Associate it with this occurrence, including when a slot is replayed.
            block = recent[-1]
            block.counts = (match[2], match[3].replace(",", ""), match[4])
            elapsed = elapsed_total.search(line)
            if elapsed:
                block.total = int(elapsed[1])
                block.estimated = False
            continue
        match = progress.match(line)
        if match:
            lag = int(match[1])
            max_lag = lag if max_lag is None else max(lag, max_lag)
            if recent:
                block = recent[-1]
                block.peak_lag = lag if block.peak_lag is None else max(lag, block.peak_lag)
        match = footer.match(line)
        if match:
            footer_reports += 1
            footer_no += match[1] == "no"

    print(f"Main-thread timing (ms, last {len(recent)} timed blocks, nearest-rank percentiles)")
    distribution("total", (block.total for block in recent))
    distribution("accounts read", (block.read for block in recent))
    print("  totals estimated from phases (elapsed time unavailable):", sum(block.estimated for block in recent))
    print("Slowest blocks: slot total_ms transactions compute_units accounts_changed")
    for block in sorted(recent, key=lambda block: block.total, reverse=True)[:5]:
        print(" ", block.slot, block.total, *block.counts)
    print("Maximum slots behind:", max_lag if max_lag is not None else "n/a")
    recent_lag = max((block.peak_lag for block in recent if block.peak_lag is not None), default=None)
    print("Maximum slots behind since the oldest retained timing:", recent_lag if recent_lag is not None else "n/a")
    print("Footer worked out ahead no:", f"{footer_no} of {footer_reports} reported" if footer_reports else "n/a")
    return unusual


def memory_report(path):
    print("\nOwn memory: time_UTC role own_MB growth_MB_per_10min")
    previous = {}
    for line in lines(path):
        fields = line.split()
        if len(fields) != 9 or not re.fullmatch(r"main|(?:workers|fetchers)\(\d+\)", fields[1]):
            continue
        stamp, role, pid = fields[:3]
        try:
            now = datetime.strptime(stamp, "%Y-%m-%dT%H:%M:%SZ")
            own = int(fields[7])
        except ValueError:
            continue
        group = role.split("(")[0]
        last = previous.get(group)
        growth = "n/a"
        if last and last[2:] == (role, pid) and now >= last[0]:
            elapsed = (now - last[0]).total_seconds()
            if elapsed < 600:
                continue
            growth = f"{(own - last[1]) * 600 / elapsed:+.1f}"
        print(f"  {stamp} {role} {own} {growth}")
        previous[group] = (now, own, role, pid)
    if not previous:
        print("  n/a")


def counters_report(run):
    names = "bad malformed invalid unavailable dropped kerneldropped rejected forked incomplete repaired".split()
    counters = {}
    for line in lines(run / "node.log"):
        if re.match(r"^\[\d+:\d\d:\d\d\] nodes=", line):
            counters = dict(re.findall(r"(?:^| )([a-z]+)=(\d+)(?= |$)", line))
    print("\nNode:", " ".join(f"{key}={counters.get(key, 'n/a')}" for key in names))
    egress = "n/a"
    for line in lines(run / "watch.log"):
        match = re.search(r"\begress(?: this run:)? (\d+) MB\b", line)
        if match:
            egress = match[1]
    print("Egress (MB):", egress)


parser = argparse.ArgumentParser(prog="run-review.sh", description="Review a running or finished step-2 log directory.")
parser.add_argument("run", nargs="?", type=Path, default=Path(os.environ.get("DATA") or "/var/lib/leansol") / "step2",
                    help="run directory (default: $DATA/step2, DATA defaults to /var/lib/leansol)")
parser.add_argument("--blocks", type=int, default=4500, metavar="N",
                    help="use the last N complete timing rows for timings and recent lag (default: 4500). Overall lag, footer counts and line kinds cover the whole replay log")
parser.add_argument("--baseline", type=Path, metavar="FILE",
                    help="known replay line kinds, one per line. Digit runs become N before taking the first 45 characters")
args = parser.parse_args()
if args.blocks <= 0:
    parser.error("--blocks must be positive")
if not args.run.is_dir():
    parser.error(f"run directory does not exist: {args.run}")
try:
    baseline = set()
    if args.baseline is not None:
        with args.baseline.open(encoding="utf-8") as stream:
            baseline = {kind(line.rstrip("\r\n")) for line in stream}
    unusual = replay_report(args.run / "replay.log", args.blocks, baseline)
    memory_report(args.run / "procs.log")
    counters_report(args.run)
    print("\nReplay line kinds outside baseline:")
    for shape in sorted(unusual):
        print(shape)
    if not unusual:
        print("(none)")
except OSError as error:
    sys.exit(f"run-review: {error}")
PY
