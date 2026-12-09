#!/bin/sh
# Summarize the existing step-2 logs. Safe to run while the watcher is writing.
exec python3 - "$@" <<'PY'
import argparse
from collections import Counter, deque
from dataclasses import dataclass, field
from datetime import datetime, timedelta
from decimal import Decimal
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
# Replay prints these times to a tenth of a ms (RunReplay.msOf); older logs have whole ms.
MS = r"\d+(?:\.\d+)?"
reads = re.compile(
    rf"^timing: slot (?P<slot>\d+): accounts read: plan (?P<plan>{MS}) ms, sending (?P<send>{MS}) ms "
    rf"\(accounts looked up (?P<lookups>{MS}) ms; (?P<loads>\d+) programs loaded here in (?P<load_ms>{MS}) ms, "
    rf"the slowest [^)]*\), waiting (?P<wait>{MS}) ms \(of it the footer worked out ahead (?P<footer>{MS}) ms, "
    rf"the next block (?P<ahead>{MS}) ms\), read here (?P<here>{MS}) ms; on the workers: "
    rf"(?P<worker_loads>\d+) programs loaded in (?P<worker_ms>{MS}) ms \(the largest [^)]*\), "
    rf"machine code grew in (?P<cold>\d+) transactions taking (?P<cold_ms>{MS}) ms \(most [^)]*\), "
    rf"the longest transaction (?P<longest>{MS}) ms \(#\d+\); every program forgotten (?P<flush>\d+) times "
    rf"\(last by [^)]*\), (?P<evicted>\d+) forgotten for the bound$"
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


# Snapshot.size prints small sizes in bytes, then MiB or GiB to one decimal.
frames = re.compile(r"^frames +(\d+(?:,\d{3})*) Zstandard frames?, the largest unpacked to "
                    r"(\d+(?:,\d{3})*(?:\.\d+)?) (bytes|MiB|GiB)$")
size_units = {"bytes": 1, "MiB": 2**20, "GiB": 2**30}
found = re.compile(r"^timing: slot \d+: found (\d+) ms after (?:its file was written|it was saved)(?:, .+)?$")
saved = re.compile(r"^state +saved at slot \d+: \d+ accounts were held, the log is [\d,]+ bytes · (\d+) ms$")
# Only the durations preceding "(ms;" are times. The trailing major-fault counts use the same phase names.
interval_lattice = re.compile(r"^phases +\d+ ms, \d+ blocks final, \d+ executed:[^(]*? lattice (\d+) ")


def number(value):
    return str(int(value)) if value == int(value) else format(value, "f")


def frame_size(value):
    for unit in ("GiB", "MiB"):
        if value >= 10 * size_units[unit]:
            return f"{value / size_units[unit]:.1f} {unit}"
    return number(value) + " bytes"


def sample_summary(label, counts, render=number):
    if not counts:
        print(f"  {label}: not present")
        return
    # Tally repeated millisecond readings in long logs without retaining every observation.
    n = sum(counts.values())
    seen = 0
    for value, frequency in sorted(counts.items()):
        if seen <= (n - 1) // 2 < seen + frequency:
            lower = value
        seen += frequency
        if seen > n // 2:
            middle = (Decimal(lower) + value) / 2
            break
    print(f"  {label}: n={n} min={render(min(counts))} median={render(middle)} max={render(max(counts))}")


def snapshot_frame_report(run):
    sizes = Counter()
    frame_counts = Counter()
    for name in ("snapshot-load.txt", "snapshot-incremental.txt"):
        for line in lines(run / name):
            match = frames.fullmatch(line)
            if match:
                frame_counts[int(match[1].replace(",", ""))] += 1
                sizes[Decimal(match[2].replace(",", "")) * size_units[match[3]]] += 1
    sample_summary("Zstandard frames per archive", frame_counts)
    sample_summary("Largest unpacked frame per archive", sizes, frame_size)


def miss_reason(tail):
    if not tail.startswith(": "):
        return "reason not logged"
    # Keep the reason, including which account fields changed. Numeric wait
    # counts, byte sizes and individual account keys would split one cause.
    reason = re.split(r" \(\d+ of its \d+ accounts sent to be hashed then\)", tail[2:], maxsplit=1)[0]
    if " it read changed in the block (" in reason:
        reason = re.sub(r"(?<=\)), [1-9A-HJ-NP-Za-km-z]{32,44}$", "", reason)
    return re.sub(r"\b\d+\b", "N", reason)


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
    reads: Optional[dict] = None


def read_report(recent):
    detailed = [block for block in recent if block.reads is not None]
    print(f"Account-read breakdown: {len(detailed)} of {len(recent)} retained blocks have details "
          "(slowest five by accounts-read time)")
    for block in sorted(detailed, key=lambda block: block.read, reverse=True)[:5]:
        r = block.reads
        print(f"  slot {block.slot}: accounts read {block.read} ms, plan {r['plan']} ms, "
              f"sending {r['send']} ms, waiting {r['wait']} ms, read here {r['here']} ms")
        print("    lookups {lookups} ms, local program loads {loads} in {load_ms} ms, "
              "footer ahead {footer} ms, next block {ahead} ms".format_map(r))
        print("    workers: {worker_loads} programs loaded in {worker_ms} ms, code grew in {cold} "
              "transactions taking {cold_ms} ms, longest {longest} ms, {flush} full flushes, "
              "{evicted} evictions".format_map(r))


def replay_report(path, limit, baseline):
    recent = deque(maxlen=limit)
    max_lag = None
    footer_reports = 0
    misses = Counter()
    block_lattice = Counter()
    interval_times = Counter()
    find_latency = Counter()
    save_stalls = Counter()
    slow_reads = timed_blocks = 0
    unusual = set()
    for line in lines(path):
        shape = kind(line)
        if shape.strip() and shape not in baseline:
            unusual.add(shape)
        match = phases.match(line)
        if match:
            slot, read, run, keep, close, lattice = map(int, match.groups())
            block_lattice[lattice] += 1
            timed_blocks += 1
            slow_reads += read >= 300
            # RunReplay includes new bank in accounts read.
            recent.append(TimedBlock(slot, read, read + run + keep + close + lattice))
            continue
        match = reads.match(line)
        if match and recent and int(match["slot"]) == recent[-1].slot:
            recent[-1].reads = match.groupdict()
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
        for pattern, counts in ((found, find_latency), (saved, save_stalls), (interval_lattice, interval_times)):
            match = pattern.match(line)
            if match:
                counts[int(match[1])] += 1
                break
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
            if match[1] == "no":
                misses[miss_reason(line[match.end():])] += 1

    print(f"Main-thread timing (ms, last {len(recent)} timed blocks, nearest-rank percentiles)")
    distribution("total", (block.total for block in recent))
    distribution("accounts read", (block.read for block in recent))
    print("  totals estimated from phases (elapsed time unavailable):", sum(block.estimated for block in recent))
    read_report(recent)
    print("Slowest blocks: slot total_ms transactions compute_units accounts_changed")
    for block in sorted(recent, key=lambda block: block.total, reverse=True)[:5]:
        print(" ", block.slot, block.total, *block.counts)
    print("Maximum slots behind:", max_lag if max_lag is not None else "n/a")
    recent_lag = max((block.peak_lag for block in recent if block.peak_lag is not None), default=None)
    print("Maximum slots behind since the oldest retained timing:", recent_lag if recent_lag is not None else "n/a")
    for label, count, total, unit in (("Footer worked out ahead no", sum(misses.values()), footer_reports, "reported"),
                                     ("Accounts read >= 300 ms", slow_reads, timed_blocks, "timed blocks")):
        flag = "FLAG" if count else "OK"
        print(f"{label}:", f"{count} of {total} {unit} [{flag}]" if total else "n/a")
    if misses:
        print("Footer misses by reason (whole log)")
        for reason, count in sorted(misses.items(), key=lambda pair: (-pair[1], pair[0])):
            print(f"  {count}  {reason}")
    print("\nSnapshot and replay measurements (whole run)")
    snapshot_frame_report(path.parent)
    sample_summary("Block-file discovery latency (ms)", find_latency)
    sample_summary("Lattice hash per block (ms)", block_lattice)
    sample_summary("Lattice per reporting interval (ms)", interval_times)
    sample_summary("Checkpoint save stall (ms)", save_stalls)
    return unusual


def levelled_off(samples):
    cutoff = samples[-1][0] - timedelta(minutes=20)
    if samples[0][0] > cutoff:
        return "n/a"
    low = high = samples[-1][1]
    later = samples[-1][0]
    # Include the sample that brackets the start of the window. A gap means
    # we cannot determine whether the RSS stayed flat throughout the period.
    for now, own in reversed(samples):
        if later - now > timedelta(minutes=10):
            return "n/a"
        low, high = min(low, own), max(high, own)
        if now <= cutoff:
            break
        later = now
    return "yes" if high - low <= 1 else "no"


@dataclass
class ProcessMemory:
    role: str
    pid: str
    samples: list = field(default_factory=list)


def process_memory_report(processes):
    print("\nPer-process own memory (rss_own_MB)")
    print("  RSS shown every 10 min and at the last observation. Growth uses the first and last observations.")
    print("  Levelled off: range <= 1 MB over the last 20 min, with samples at most 10 min apart.")
    print("  role pid growth_MB/h levelled_off time_UTC=rss_own_MB")
    if not processes:
        print("  n/a (no per-process RSS samples)")
    for process in processes:
        samples = process.samples
        first, last = samples[0], samples[-1]
        hours = (last[0] - first[0]).total_seconds() / 3600
        growth = f"{(last[1] - first[1]) / hours:+.1f}" if hours else "n/a"
        shown = [first]
        for sample in samples[1:]:
            if sample[0] - shown[-1][0] >= timedelta(minutes=10) or sample == last:
                shown.append(sample)
        history = " ".join(f"{now:%Y-%m-%dT%H:%M:%SZ}={own}" for now, own in shown)
        print(f"  {process.role} {process.pid} {growth} {levelled_off(samples)} {history}")


def memory_report(path):
    print("\nOwn memory: time_UTC role own_MB growth_MB_per_10min")
    previous = {}
    processes = []
    current = {}
    for line in lines(path):
        fields = line.split()
        # (9 columns, or 11 since procs.log also has rss_shmem_MB and pss_own_MB)
        if len(fields) not in (9, 11):
            continue
        stamp, role, pid = fields[:3]
        try:
            now = datetime.strptime(stamp, "%Y-%m-%dT%H:%M:%SZ")
            own = int(fields[7])
        except ValueError:
            continue
        if pid.isdigit() and re.fullmatch(r"main|hash|prover|[wfsc]\d+", role):
            process = current.get(role)
            if not process or pid != process.pid or now < process.samples[-1][0]:
                process = ProcessMemory(role, pid)
                processes.append(process)
                current[role] = process
            samples = process.samples
            if samples and samples[-1][0] == now:
                samples[-1] = (now, own)
            else:
                samples.append((now, own))
        if not re.fullmatch(r"main|(?:workers|fetchers|checkers|others)\(\d+\)", role):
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
    process_memory_report(processes)


def counters_report(run):
    names = "bad malformed invalid unavailable dropped kerneldropped rejected forked incomplete repaired".split()
    counters = {}
    for line in lines(run / "node.log"):
        if re.match(r"^\[\d+:\d\d:\d\d\] nodes=", line):
            counters = dict(re.findall(r"(?:^| )([a-z]+)=(\d+)(?= |$)", line))
    print("\nNode:", " ".join(f"{key}={counters.get(key, 'n/a')}" for key in names))

    causes = {}
    for line in lines(run / "metrics.prom"):
        sample = re.fullmatch(r'leansol_records_malformed_by_cause_total\{cause="([a-z0-9_]+)"\}\s+([0-9]+)', line)
        if sample:
            causes[sample[1]] = int(sample[2])
    print("Malformed gossip messages by cause (last metrics scrape, a message can have several causes)")
    if not causes:
        print("  n/a (no cause counters in metrics.prom)")
    elif not any(causes.values()):
        print("  none")
    else:
        for cause, count in sorted(causes.items(), key=lambda item: (-item[1], item[0])):
            if count:
                print(f"  {cause} {count}")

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
                    help="use the last N complete timing rows for timings and recent lag (default: 4500). Overall lag, flagged counts and line kinds cover the whole replay log")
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
