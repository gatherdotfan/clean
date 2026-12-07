"""Sweep offline replay and snapshot settings on the run-4 test bed."""

import argparse
import csv
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import socket
import subprocess
import sys
import tempfile

from testbed_replay import measure
from testbed_plan import options, plan
from testbed_snapshot import find_archives, run_snapshots, validate_pair

PREFIX = "s3://lean-client-runs-950315822039/run4"
HERE = Path(__file__).resolve().parent
SLOT_FILE = re.compile(r"(0|[1-9][0-9]*)\.block")
COLUMNS = ["cell", "flags", "status", "blocks", "match", "p50_ms", "p90_ms", "p99_ms",
           "timing_ms", "interval_phases_ms", "max_rss_kib", "processes", "first_slot", "last_slot", "page_cache"]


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

Replay varies one factor at a time around the default or the feature's own
control. Each cell has fresh state. Snapshot cells load a full archive and its
incremental. See deploy/ec2/README.md for archive names, coverage and metrics.

Examples:
  deploy/ec2/testbed.sh --dry-run
  deploy/ec2/testbed.sh --input /data/run4 --first 478158802 --last 478158820 --out /data/sweep""")
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--input", type=Path, help="already staged run directory")
    source.add_argument("--s3", default=PREFIX, help="S3 source prefix")
    parser.add_argument("--manifest", type=Path, help="local list of exact S3 keys")
    parser.add_argument("--binary", type=Path, default=HERE.parents[1] / "build/leansol")
    parser.add_argument("--first", type=int)
    parser.add_argument("--last", type=int)
    parser.add_argument("--count", type=int)
    parser.add_argument("--out", type=Path, help="new directory for this sweep")
    parser.add_argument("--save-flag", help="save option to test, e.g. --save-flag=--save or --save-flag=--save-every=8")
    parser.add_argument("--save-every", type=int, default=1, help="numeric save interval to test when the advertised save option takes a number")
    parser.add_argument("--reward-workers", type=int, default=2, help="worker count to test beside the binary default")
    parser.add_argument("--dry-run", action="store_true", help="print cells and coverage using only the binary's help screens")
    parser.add_argument("--allow-uncovered", action="store_true", help="run despite listed replay or snapshot coverage gaps")
    parser.add_argument("--allow-slow-copy", action="store_true", help="allow full state copies if the cross-directory reflink probe fails")
    parser.add_argument("--warm-cells", default="", help="replay cells (numbers, comma-separated, or 'all') measured warm too: "
                        "each runs again on a fresh state copy whose files were first read into the page cache")
    parser.add_argument("--full-key", help="exact archive/snapshot-*.tar.zst key under the S3 prefix")
    parser.add_argument("--incremental-key", help="exact archive/incremental-snapshot-*.tar.zst key under the S3 prefix")
    args = parser.parse_args()
    if not args.dry_run and None in (args.first, args.last, args.out):
        parser.error("--first, --last and --out are required for a sweep")
    if any(slot is not None and not 0 <= slot < 2**64 for slot in (args.first, args.last)):
        parser.error("slots must be unsigned 64-bit numbers")
    if (args.first is not None and args.last is not None and args.first > args.last) or (args.count is not None and args.count < 1):
        parser.error("require first <= last and a positive block count")
    if args.input and (args.manifest or args.full_key or args.incremental_key):
        parser.error("--manifest and archive keys apply to S3 inputs")
    if bool(args.full_key) != bool(args.incremental_key):
        parser.error("give --full-key and --incremental-key together")
    if args.save_every < 1:
        parser.error("--save-every must be positive")
    if args.reward_workers < 1:
        parser.error("--reward-workers must be positive")
    if args.save_flag and not re.fullmatch(r"--save(?:-[a-z0-9]+)*(?:=\d+)?", args.save_flag):
        parser.error("--save-flag must name a save option, optionally with its numeric value")
    if not re.fullmatch(r"(all|[1-9][0-9]*(,[1-9][0-9]*)*)?", args.warm_cells):
        parser.error("--warm-cells takes cell numbers, comma-separated, or 'all'")
    return args


def warm_cells(spec, count):
    """The replay cells to measure warm as well as cold (`--warm-cells`), by number from 1."""
    if spec == "all":
        return set(range(1, count + 1))
    return {int(n) for n in spec.split(",") if n}


def read_into_page_cache(state):
    """Reads every file of `state` once, so that the replay finds it in the page cache. A reflinked copy is a new
    file with nothing cached, so a cold cell reads the store from the disk as a restarted node does; a warm one
    reads it as a node that has been running does. Nothing is written."""
    total, chunk = 0, bytearray(16 << 20)
    for root, _, names in os.walk(state):
        for name in names:
            path = Path(root) / name
            if path.is_symlink() or not path.is_file():
                continue
            with path.open("rb", buffering=0) as f:
                while n := f.readinto(chunk):
                    total += n
    return total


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
        elif re.fullmatch(r"archive/(?:incremental-)?snapshot-[0-9]+-(?:[0-9]+-)?[1-9A-HJ-NP-Za-km-z]+\.tar\.zst", key):
            keys.add(key)
        elif path.parent == PurePosixPath("step2/blocks") and (match := SLOT_FILE.fullmatch(path.name)):
            if args.first <= int(match[1]) <= args.last:
                keys.add(key)
    if "state-pre/state.json" not in keys or "state-pre/manifest.bin" not in keys:
        raise ValueError("inventory lacks the starting store; provide its complete exact-key --manifest")
    if args.full_key:
        archives = {args.full_key, args.incremental_key}
        if any(PurePosixPath(key).parent != PurePosixPath("archive") or str(PurePosixPath(key)) != key for key in archives):
            raise ValueError("archive keys must be exact object names under archive/")
        keys = {key for key in keys if not key.startswith("archive/")} | archives
    full = sorted(k for k in keys if k.startswith("archive/snapshot-"))
    incremental = sorted(k for k in keys if k.startswith("archive/incremental-snapshot-"))
    if len(full) != 1 or len(incremental) != 1:
        raise ValueError("inventory must name one full and one incremental archive; supply both exact archive keys or --manifest")
    validate_pair(PurePosixPath(full[0]).name, PurePosixPath(incremental[0]).name)
    for key in sorted(keys):
        copy_object(prefix, key, destination / key)


def offline(command, **kwargs):
    if {name for _, name in socket.if_nameindex()} != {"lo"}:
        inside = ["sh", "-ec", 'ip link set lo up; exec "$@"', "testbed"]
        if os.geteuid():
            inside += ["setpriv", f"--reuid={os.getuid()}", f"--regid={os.getgid()}", "--init-groups",
                       "env", "PATH=" + os.environ["PATH"]]
        command = ([] if os.geteuid() == 0 else ["sudo"]) + ["unshare", "--net", "--"] + inside + command
    return subprocess.run(command, check=True, text=True, **kwargs)


def copy_mode(initial, out, allow_slow):
    # Test the actual source/destination pair: a clone on the output filesystem
    # alone can succeed even when a cross-device clone of state-pre fails.
    filesystem = subprocess.check_output(["stat", "-f", "-c", "%T", "--", out], text=True).strip()
    if filesystem == "xfs" and shutil.which("xfs_info"):
        info = subprocess.run(["xfs_info", out], capture_output=True, text=True)
        feature = re.search(r"\breflink=[01]\b", info.stdout)
        if feature:
            filesystem += " " + feature.group()
    with tempfile.TemporaryDirectory(prefix="reflink-", dir=out) as tmp:
        probe = subprocess.run(["cp", "--reflink=always", "--", initial / "state.json", tmp],
                               capture_output=True, text=True)
    if probe.returncode == 0:
        print(f"state copy: {filesystem}, reflink probe passed", flush=True)
        return "--reflink=always"
    message = f"state-pre to output reflink probe failed ({filesystem}): {probe.stderr.strip()}"
    if not allow_slow:
        raise ValueError(f"{message}; use a reflink-capable filesystem or opt into --allow-slow-copy")
    print(f"state copy: {message}; full copies permitted", file=sys.stderr)
    return "--reflink=auto"


def sweep(args, source, binary, out, cells):
    if {name for _, name in socket.if_nameindex()} != {"lo"}:
        raise ValueError("testbed requires a network namespace containing only loopback")
    find_archives(source)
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
    if resume and not args.resume_supported:
        raise ValueError("a saved checkpoint requires replay --resume")
    mode = copy_mode(initial, out, args.allow_slow_copy)
    expected, baseline_hash = None, None
    with tempfile.TemporaryDirectory(prefix="blocks-", dir=out) as selected, (out / "results.tsv").open("x") as tsv:
        for _, p in files:
            subprocess.run(["cp", "--reflink=auto", "--", p, selected], check=True)
        writer = csv.writer(tsv, delimiter="\t", lineterminator="\n")
        writer.writerow(COLUMNS)
        warm = warm_cells(getattr(args, "warm_cells", ""), len(cells["replay"]))
        for number, flags in enumerate(cells["replay"], start=1):
            for cache in ["cold", "warm"] if number in warm else ["cold"]:
                cell = out / (f"cell-{number:04d}" + ("-warm" if cache == "warm" else ""))
                cell.mkdir()
                with tempfile.TemporaryDirectory(prefix="work-", dir=out) as work:
                    state = Path(work) / "state"
                    subprocess.run(["cp", "-aL", mode, "--", initial, state], check=True)
                    if cache == "warm":
                        print(f"cell {number}: {read_into_page_cache(state)} bytes of the state copy read into the page cache",
                              flush=True)
                    row, slots, final_hash = measure(binary, state, selected, count, resume, flags, cell, number,
                                                     expected_slots=expected, expected_hash=baseline_hash)
                if row[2] == "ok" and (slots[0] != args.first or slots[-1] != args.last):
                    row[2] = "wrong slot range"
                row.append(cache)
                writer.writerow(row)
                tsv.flush()
                if row[2] != "ok":
                    raise ValueError(f"cell {number} ({cache}): {row[2]} (see {cell / 'replay.log'})")
                print(f"cell {number} ({cache}): p50/p90/p99 {row[5]}/{row[6]}/{row[7]} ms", flush=True)
                if expected is None:
                    expected, baseline_hash = slots, final_hash
    run_snapshots(binary, source, out, cells["snapshot"])


def main():
    if sys.argv[1:] == ["--run-staged"]:
        job = json.load(sys.stdin)
        sweep(argparse.Namespace(**job["settings"]), Path(job["source"]), Path(job["binary"]),
              Path(job["out"]), job["cells"])
        return
    args = arguments()
    binary = args.binary.resolve(strict=True)
    usage = {name: offline([str(binary), *subcommand, "--help"], stdout=subprocess.PIPE).stdout
             for name, subcommand in [("node", []), ("replay", ["replay"]), ("snapshot", ["snapshot"])]}
    cells = plan(usage, args)
    if args.dry_run:
        return
    out = args.out.resolve()
    source = args.input.resolve(strict=True) if args.input else out / "inputs"
    if out == source / "state-pre" or source / "state-pre" in out.parents:
        raise ValueError("use an output directory outside state-pre")
    out.mkdir(parents=True)
    if not args.input:
        fetch_inputs(args, source)
    job = dict(settings=dict(first=args.first, last=args.last, count=args.count, allow_slow_copy=args.allow_slow_copy,
                            warm_cells=args.warm_cells,
                            resume_supported="--resume" in options(usage["replay"], "replay")),
               source=str(source), binary=str(binary), out=str(out), cells=cells)
    sys.stdout.flush()
    offline([sys.executable, str(Path(__file__).resolve()), "--run-staged"], input=json.dumps(job))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"testbed: {error}")
