"""Run an offline replay matrix over one fixed set of run-4 blocks."""

import argparse
from collections import Counter
import csv
import itertools
import json
import os
from pathlib import Path, PurePosixPath
import re
import shlex
import signal
import socket
import subprocess
import sys
import tempfile

PREFIX = "s3://lean-client-runs-950315822039/run4"
HERE = Path(__file__).resolve().parent
SLOT_FILE = re.compile(r"(0|[1-9][0-9]*)\.block")
DETAIL = re.compile(r"^slot (\d+): \d+ transactions \(\d+ failed\), .* · (\d+) ms$")
VERDICT = re.compile(r"^\s*the block's \S+\s+(MATCH|\(differs\))(?=\s|$)")
TIMING = re.compile(r"^timing: slot (\d+): (new bank \d+ ms, accounts read .*)$")
CHECKS = re.compile(r"^timing: slot (\d+): waited (\d+) ms for the signature checks$")
PHASE = re.compile(r"^phases\s+\d+ ms, \d+ blocks final, \d+ executed: (.*?) \(ms;")
HELP_FLAG = re.compile(r"^\s*(--[a-z0-9-]+)(?=\s|$)")
COLUMNS = ["cell", "flags", "status", "blocks", "match", "p50_ms", "p90_ms", "p99_ms",
           "timing_ms", "interval_phases_ms", "max_rss_kib", "processes", "first_slot", "last_slot"]


def arguments():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="""Inputs are run4/state-pre and run4/step2/blocks. Supply --input for staged
files, or use exact S3 object reads from --s3 (default: the run4 prefix).
The default inventory is step2/upload.log. For an older/incomplete log,
--manifest FILE takes prefix-relative object keys, one per line.

--first and --last are inclusive block slots. The state must precede the
first block. Missing slot numbers are allowed. For a range containing fork
files, give the number of blocks on its chain with --count. Replay uses
--resume if state-pre/live/bank.bin exists. State-final metadata stays separate.

Each supported combination gets fresh state, a replay log, process CPU/RSS
and one results.tsv row. Omitted flags use the binary's defaults. Linux
process-exit accounting includes short-lived workers. User and system CPU are
exclusive to each process and measured in kernel clock ticks; max_rss_kib
is the largest individual process high-water mark. timing_ms sums the printed
per-block phases (accounts read includes new bank); interval_phases_ms sums
the separate 'phases' lines. A hash mismatch stops the sweep immediately.

Example:
  deploy/ec2/testbed.sh --input /data/run4 --first 478158802 --last 478158820 --out /data/sweep""")
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--input", type=Path, help="already staged run directory")
    source.add_argument("--s3", default=PREFIX, help="S3 source prefix")
    parser.add_argument("--manifest", type=Path, help="local list of exact S3 keys")
    parser.add_argument("--binary", type=Path, default=HERE.parents[1] / "build/leansol")
    parser.add_argument("--first", required=True, type=int)
    parser.add_argument("--last", required=True, type=int)
    parser.add_argument("--count", type=int)
    parser.add_argument("--out", type=Path, required=True, help="new directory for this sweep")
    parser.add_argument("--save-flag", help="save option to test, e.g. --save-flag=--save or --save-flag=--save-every=8")
    parser.add_argument("--save-every", type=int, default=1, help="numeric save interval to test when the advertised save option takes a number")
    parser.add_argument("--reward-workers", type=int, default=2, help="worker count to test beside the binary default")
    args = parser.parse_args()
    if not (0 <= args.first <= args.last < 2**64) or (args.count is not None and args.count < 1):
        parser.error("require 0 <= first <= last and a positive block count")
    if args.input and args.manifest:
        parser.error("--manifest applies to S3 inputs")
    if args.save_every < 1:
        parser.error("--save-every must be positive")
    if args.reward_workers < 1:
        parser.error("--reward-workers must be positive")
    if args.save_flag and not re.fullmatch(r"--save(?:-[a-z0-9]+)*(?:=\d+)?", args.save_flag):
        parser.error("--save-flag must name a save option, optionally with its numeric value")
    return args


def copy_object(prefix, key, dest):
    dest.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(["aws", "s3", "cp", "--no-progress", f"{prefix}/{key}", str(dest)], check=True)


def fetch_inputs(args, destination):
    prefix = args.s3.rstrip("/")
    if not re.fullmatch(r"s3://[^/\s]+(?:/[^\s]+)*", prefix):
        raise ValueError("invalid S3 prefix")
    if args.manifest:
        inventory = args.manifest
    else:
        inventory = destination / "step2/upload.log"
        copy_object(prefix, "step2/upload.log", inventory)
    keys = set()
    for line in inventory.read_text().splitlines():
        if not args.manifest:
            match = re.match(r"^upload: .+ to (s3://.+)$", line)
            if not match or not match[1].startswith(prefix + "/"):
                continue
            key = match[1][len(prefix) + 1:]
        else:
            key = line
            if not key or key.startswith("#"):
                continue
        path = PurePosixPath(key)
        if path.is_absolute() or ".." in path.parts or str(path) != key or any(ord(c) < 32 for c in key):
            raise ValueError(f"invalid relative object key {key!r}")
        if key.startswith("state-pre/") or re.fullmatch(r"(?:state-final/)?(?:rewards\.bin|stakes-\d+\.bin|bank\.bin|state\.json)", key):
            keys.add(key)
        elif path.parent == PurePosixPath("step2/blocks") and (match := SLOT_FILE.fullmatch(path.name)):
            if args.first <= int(match[1]) <= args.last:
                keys.add(key)
    if "state-pre/state.json" not in keys or "state-pre/manifest.bin" not in keys:
        raise ValueError("inventory lacks the starting store; provide its complete exact-key --manifest")
    for key in sorted(keys):
        copy_object(prefix, key, destination / key)


def namespace(source, binary, out):
    # Stage AWS reads outside the namespace. Both --help and replay run inside.
    cmd = [sys.executable, str(Path(__file__).resolve()), *sys.argv[1:]]
    env = dict(os.environ, TESTBED_SOURCE=str(source), TESTBED_BIN=str(binary), TESTBED_OUT=str(out))
    if {name for _, name in socket.if_nameindex()} == {"lo"}:
        os.execve(sys.executable, cmd, env)
    inside = ["sh", "-ec", 'ip link set lo up; exec "$@"', "testbed"]
    if os.geteuid():
        inside += ["setpriv", f"--reuid={os.getuid()}", f"--regid={os.getgid()}", "--init-groups",
                   "env", "PATH=" + os.environ["PATH"], "TESTBED_SOURCE=" + str(source),
                   "TESTBED_BIN=" + str(binary), "TESTBED_OUT=" + str(out)]
    launch = ([] if os.geteuid() == 0 else ["sudo"]) + ["unshare", "--net", "--"] + inside + cmd
    os.execvpe(launch[0], launch, env)


def matrix(help_text, args, resume):
    definitions = {}
    for line in help_text.splitlines():
        if match := HELP_FLAG.match(line):
            definitions[match[1]] = line[match.end():].lstrip()
    for required in ["--state", "--blocks", "--count", "--timing"] + (["--resume"] if resume else []):
        if required not in definitions:
            raise ValueError(f"replay help lacks required option {required}")
    save = (args.save_flag or "").partition("=")
    save_name = save[0]
    if not save_name:
        candidates = [s for s in definitions if s == "--save" or s.startswith("--save-")]
        if len(candidates) > 1:
            raise ValueError("multiple save options; select the sweep option with --save-flag")
        save_name = candidates[0] if candidates else "--save"
    save_value = save[2]
    if save_name in definitions and not save[1]:
        parameter = definitions[save_name].split()[:1]
        if parameter and parameter[0] in ("N", "SLOTS", "BLOCKS", "SECONDS", "SECS", "MS"):
            save_value = str(args.save_every)
        elif parameter and re.fullmatch(r"[A-Z][A-Z_]*", parameter[0]):
            raise ValueError(f"{save_name} expects {parameter[0]}; cannot infer a safe replay argument")
    axes = [
        ("--workers", ["0", "2", "7"]), ("--worker-spin-us", ["0", None]),
        ("--dispatch", [str(i) for i in range(8)]), ("--account-cache", ["0", None]),
        ("--program-cache", ["0", None]), ("--lattice-deltas", [None, ""]),
        ("--reward-workers", [None, str(args.reward_workers)]), (save_name, [None, save_value])]
    choices = []
    for option, values in axes:
        if option not in definitions:
            print(f"SKIP {option}: absent from replay --help", file=sys.stderr)
            continue
        choices.append([[] if value is None else [option, value] if value else [option] for value in values])
    for cell in itertools.product(*choices):
        yield [arg for axis in cell for arg in axis]


def rank(values, percentile):
    return values[(len(values) * percentile + 99) // 100 - 1] if values else ""


def measure(binary, state, blocks, count, resume, flags, cell, number):
    argv = [str(binary), "replay", "--state", str(state), "--blocks", str(blocks), "--count", str(count),
            "--timing"] + (["--resume"] if resume else []) + flags
    cpu = cell / "cpu.tsv"
    command = [sys.executable, str(HERE / "replay-cpu.py"), str(cpu), "--", *argv]
    slots, durations, matches = [], [], 0
    phase_slots, timing, intervals = [], Counter(), Counter()
    verdicts, mismatch = 0, False
    problem = ""
    with (cell / "replay.log").open("x") as log, subprocess.Popen(
            command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace",
            start_new_session=True) as proc:
        try:
            for line in proc.stdout:
                log.write(line)
                if mismatch:
                    continue
                if found := DETAIL.match(line):
                    slots.append(int(found[1]))
                    durations.append(int(found[2]))
                elif found := VERDICT.match(line):
                    verdicts += 1
                    if verdicts != len(slots):
                        problem = "hash verdict without its block"
                    if found[1] == "MATCH":
                        matches += 1
                    else:
                        mismatch = True
                        print(f"cell {number}: bank hash differs at slot {slots[-1] if slots else '?'}", file=sys.stderr)
                        proc.send_signal(signal.SIGUSR1)
                elif found := TIMING.match(line):
                    phase_slots.append(int(found[1]))
                    for name, value in re.findall(r"([^,]+?) (\d+) ms(?:, |$)", found[2]):
                        timing[name.strip()] += int(value)
                elif found := CHECKS.match(line):
                    timing["signature checks"] += int(found[2])
                elif found := PHASE.match(line):
                    for name, value in re.findall(r"(\S+) (\d+)", found[1]):
                        intervals[name] += int(value)
                elif "unknown option " in line or "unknown flag " in line:
                    problem = line.strip()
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
    if mismatch:
        problem = "MISMATCH"
    elif rc:
        problem = problem or f"replay exit {rc}"
    elif slots != sorted(set(slots)) or verdicts != count or matches != count or len(slots) != count:
        problem = problem or "incomplete block or MATCH count"
    elif phase_slots != slots:
        problem = problem or "missing per-block phase timing"
    durations.sort()
    row = [number, shlex.join(flags), problem or "ok", len(slots), matches,
           *(rank(durations, p) for p in (50, 90, 99)), json.dumps(timing), json.dumps(intervals),
           max((int(row["max_rss_kib"]) for row in records), default=""), json.dumps(records),
           slots[0] if slots else "", slots[-1] if slots else ""]
    return row, slots


def sweep(args, source, binary, out):
    if {name for _, name in socket.if_nameindex()} != {"lo"}:
        raise ValueError("replay requires a network namespace containing only loopback")
    initial = source / "state-pre"
    if not all((initial / name).is_file() for name in ("state.json", "manifest.bin")):
        raise ValueError(f"{initial} lacks state.json or manifest.bin")
    resume = (initial / "live/bank.bin").exists()
    files = sorted((int(m[1]), p) for p in (source / "step2/blocks").iterdir()
                   if (m := SLOT_FILE.fullmatch(p.name)) and args.first <= int(m[1]) <= args.last)
    if not files or files[0][0] != args.first or files[-1][0] != args.last:
        raise ValueError("saved blocks do not contain both requested range endpoints")
    count = args.count or len(files)
    if count > len(files):
        raise ValueError("requested count exceeds the number of archived blocks in range")
    help_text = subprocess.run([binary, "replay", "--help"], check=True, stdout=subprocess.PIPE,
                               text=True).stdout
    cells = matrix(help_text, args, resume)
    expected = None
    with tempfile.TemporaryDirectory(prefix="blocks-", dir=out) as selected, (out / "results.tsv").open("x") as tsv:
        for _, p in files:
            subprocess.run(["cp", "--reflink=auto", "--", p, selected], check=True)
        writer = csv.writer(tsv, delimiter="\t", lineterminator="\n")
        writer.writerow(COLUMNS)
        for number, flags in enumerate(cells, start=1):
            cell = out / f"cell-{number:04d}"
            cell.mkdir()
            with tempfile.TemporaryDirectory(prefix="work-", dir=out) as work:
                state = Path(work) / "state"
                subprocess.run(["cp", "-aL", "--reflink=auto", "--", initial, state], check=True)
                row, slots = measure(binary, state, selected, count, resume, flags, cell, number)
            if row[2] == "ok" and (slots[0] != args.first or slots[-1] != args.last or
                                   (expected is not None and slots != expected)):
                row[2] = "wrong slot range"
            writer.writerow(row)
            tsv.flush()
            if row[2] != "ok":
                raise ValueError(f"cell {number}: {row[2]} (see {cell / 'replay.log'})")
            expected = slots


def main():
    args = arguments()
    if "TESTBED_SOURCE" in os.environ:
        sweep(args, Path(os.environ["TESTBED_SOURCE"]), Path(os.environ["TESTBED_BIN"]), Path(os.environ["TESTBED_OUT"]))
        return
    binary, out = args.binary.resolve(strict=True), args.out.resolve()
    source = args.input.resolve(strict=True) if args.input else out / "inputs"
    if out == source / "state-pre" or source / "state-pre" in out.parents:
        raise ValueError("use an output directory outside state-pre")
    out.mkdir(parents=True)
    if not args.input:
        fetch_inputs(args, source)
    namespace(source, binary, out)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"testbed: {error}")
