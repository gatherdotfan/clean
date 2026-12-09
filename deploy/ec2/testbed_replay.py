"""Plan and measure fixed-range replay cells for the offline test bed."""

from collections import Counter
import csv
import json
import os
from pathlib import Path
import re
import shlex
import signal
import subprocess
import sys


def matrix(definitions, args):
    """Start with the unmodified binary defaults; add one factor per comparison."""
    cells = [[]]

    def advertised(option):
        if option in definitions:
            return True
        print(f"SKIP {option}: absent from replay --help", file=sys.stderr)
        return False

    def add(setup, option, *values):
        if not advertised(option):
            return
        missing = [flag for flag in setup if flag.startswith("--") and flag not in definitions]
        if missing:
            print(f"SKIP {option}: requires {' '.join(missing)}", file=sys.stderr)
            return
        for value in values or (None,):
            flags = [*setup, option]
            if value is not None:
                flags.append(str(value))
            cells.append(flags)

    add([], "--workers", 0, 2, 7)
    # Worker spin, scheduling, code caching and per-worker deltas all require
    # actual workers. Their comparison cell (--workers 7) is already present.
    workers = ["--workers", "7"]
    add(workers, "--worker-spin-us", 0)
    add(workers, "--dispatch", *range(8))
    add(workers, "--program-cache", 0)
    add(workers, "--lattice-deltas")
    deltas = [*workers, "--lattice-deltas"]
    add(deltas, "--send-most", 4096)
    add(deltas, "--lattice-deltas-check")
    # Store hints overlap a block's cold reads: without workers, and with them.
    add([], "--store-hints")
    add(workers, "--store-hints")
    add([], "--account-cache", 0)
    if "--account-cache-check" in definitions and "--account-cache" in definitions:
        # Positive explicit cache size even if the machine's default is zero.
        add([], "--account-cache", 1)
    add(["--account-cache", "1"], "--account-cache-check")
    add([], "--signatures", 1)
    # The pool works out precompiles without transaction workers.
    signatures = ["--signatures", "1"] if "--signatures" in definitions else []
    add(signatures, "--check-precompiles")
    # The certificates too are checked ahead, in the Prover process, with --signatures.
    add(signatures, "--check-certs")
    add([], "--blake3", "native")
    # p-token natively: on, without workers and with them, and both ways (which stops at a difference)
    add([], "--token-native", "on", "shadow")
    add(workers, "--token-native", "on")
    add([], "--reward-workers", args.reward_workers)

    save_name, _, value = (args.save_flag or "").partition("=")
    if not save_name:
        candidates = [s for s in ("--save", "--save-every") if s in definitions]
        if len(candidates) > 1:
            raise ValueError("multiple save options; select the sweep option with --save-flag")
        save_name = candidates[0] if candidates else "--save"
    if save_name == "--save-slices":
        raise ValueError("--save-flag selects the save trigger; --save-slices is a separate axis")
    save_args = []
    if advertised(save_name):
        param = definitions[save_name].split()[:1]
        if not value and param and re.fullmatch(r"[A-Z][A-Z_]*", param[0]):
            if param[0] not in ("N", "SLOTS", "BLOCKS", "SECONDS", "SECS", "MS", "US"):
                raise ValueError(f"{save_name} expects {param[0]}; provide its value with --save-flag")
            value = str(args.save_every)
        save_args = [save_name] + ([value] if value else [])
        cells.append(save_args)
    # Stream H takes a duration in microseconds. The periodic save must happen
    # inside the measured range for its slices to be exercised.
    if save_args:
        add(save_args, "--save-slices", 1000)
    elif advertised("--save-slices"):
        print("SKIP --save-slices: no advertised save trigger for the fixed range", file=sys.stderr)

    for flag in ("--lines", "--interpret", "--follow"):
        if flag in definitions:
            add([], flag)
    if "--trace" in definitions:
        add([], "--trace", 0)

    # Main currently accepts these two offline, but their behavior needs a
    # live replay. Keep the requested argument cells distinct from that test.
    for option, values in (("--certs-aside", ()), ("--warm", (100000,))):
        add([], option, *values)
        if option in definitions:
            print(f"OFFLINE ARGUMENT ONLY {option}: live behavior is due on the next live run", file=sys.stderr)
    return cells


DETAIL = re.compile(r"^slot (\d+): \d+ transactions \(\d+ failed\), .* · (\d+) ms$")
VERDICT = re.compile(r"^\s*the block's (\S+)\s+(MATCH|\(differs\))(?=\s|$)")
TIMING = re.compile(r"^timing: slot (\d+): (new bank \d+ ms, accounts read .*)$")
CHECKS = re.compile(r"^timing: slot (\d+): waited (\d+) ms for the signature checks$")
PHASE = re.compile(r"^phases\s+\d+ ms, \d+ blocks final, \d+ executed: (.*?) \(ms;")


def rank(values, percentile):
    return values[(len(values) * percentile + 99) // 100 - 1] if values else ""


def measure(binary, state, blocks, count, resume, flags, cell, number, expected_slots=None, expected_hash=None):
    argv = [str(binary), "replay", "--state", str(state), "--blocks", str(blocks), "--count", str(count),
            "--timing"] + (["--resume"] if resume else []) + flags
    cpu = cell / "cpu.tsv"
    command = [sys.executable, str(Path(__file__).with_name("replay-cpu.py")), str(cpu), "--", *argv]
    slots, durations, matches = [], [], 0
    phase_slots, timing, intervals = [], Counter(), Counter()
    final_hash = ""
    problem = ""
    with (cell / "replay.log").open("x") as log, subprocess.Popen(
            command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace",
            start_new_session=True) as proc:
        try:
            for line in proc.stdout:
                log.write(line)
                if problem:
                    continue
                if found := TIMING.match(line):
                    phase_slots.append(int(found[1]))
                    for name, value in re.findall(r"([^,]+?) (\d+) ms(?:, |$)", found[2]):
                        timing[name.strip()] += int(value)
                elif found := CHECKS.match(line):
                    timing["signature checks"] += int(found[2])
                elif found := DETAIL.match(line):
                    slots.append(int(found[1]))
                    durations.append(int(found[2]))
                elif found := VERDICT.match(line):
                    if found[2] == "(differs)":
                        print(f"cell {number}: bank hash differs at slot {slots[-1] if slots else '?'}", file=sys.stderr)
                        problem = "MISMATCH"
                    elif "SIGNATURES DO NOT VERIFY" in line:
                        problem = line.strip()
                    elif matches + 1 != len(slots):
                        problem = "hash verdict without its block"
                    else:
                        matches += 1
                        final_hash = found[1]
                elif found := PHASE.match(line):
                    for name, value in re.findall(r"(\S+) (\d+)", found[1]):
                        intervals[name] += int(value)
                elif (line.startswith("leansol replay: ") and
                      ("the account cache " in line or "checkers' codes" in line or "lattice hash" in line)):
                    problem = line.strip()
                elif "unknown option " in line or "unknown flag " in line:
                    problem = line.strip()
                if problem:
                    proc.send_signal(signal.SIGUSR1)
        except BaseException:
            os.killpg(proc.pid, signal.SIGKILL)
            raise
        rc = proc.wait()
    records = []
    if cpu.is_file():
        with cpu.open() as stream:
            records = list(csv.DictReader(stream, delimiter="\t"))
    if not records:
        problem = problem or "missing per-process accounting"
    if rc:
        problem = problem or f"replay exit {rc}"
    if slots != sorted(set(slots)) or matches != count or len(slots) != count:
        problem = problem or "incomplete block or MATCH count"
    if phase_slots != slots:
        problem = problem or "missing per-block phase timing"
    if expected_slots is not None and (slots != expected_slots or final_hash != expected_hash):
        problem = problem or "range or bank hash differs from the offline reference"
    durations.sort()
    row = [number, shlex.join(flags), problem or "ok", len(slots), matches,
           *(rank(durations, p) for p in (50, 90, 99)), json.dumps(timing), json.dumps(intervals),
           max((int(row["max_rss_kib"]) for row in records), default=""), json.dumps(records),
           slots[0] if slots else "", slots[-1] if slots else ""]
    return row, slots, final_hash
