#!/usr/bin/env python3
"""Head-to-head (runs/research/h2h-plan.md): upstream's build against ours, flags off and on, on the same machine,
the same starting state and the same blocks (run 4's state-pre and the gap-free stretch after it).

Builds: U, upstream's HEAD built with its own Makefile and bootstrap compiler; A, ours, `make`; B, ours,
`make LEANC_FLAGS="<bed1b's B flags>"`. Every pass starts from a fresh copy of the state; a copy for build U has
its live/bank.bin rewritten from our LSBANK02 to upstream's LSBANK01 (the same fields, less the two counters ours
added: lamports per signature and signatures, which upstream takes as 5000 and 0), which is all upstream needs to
resume from it (the store, the log of changes, stake-keys.bin and the block files are the same format in both).
Upstream therefore starts with a fee of 5000 lamports a signature and an empty status cache; the run says so at its
start and end and in OUT/bank-note.txt.

Cells run in ROUNDS interleaved rounds, the order rotated each round. The primed cell gets its records
(verified.bin, warm-programs.bin, warm-code.bin) from one priming pass over the same blocks, as bed 1b does: an
upper bound for what the records give; the cold cell is the same build and flags with no records (a first start).

Every pass must MATCH every footer, and every slot's worked bank hash must equal the first seen for it in any build
(out/reference.tsv): a cell stops at the first difference. One row per pass in OUT/results.tsv (bed1b's columns,
then startup_s: launch to the start of block 1, and p50/p90/p99 of blocks 21 to the end), medians per cell in
OUT/summary.tsv.

  deploy/ec2/h2h.py --plan
  deploy/ec2/h2h.py --state /data/run4/state-pre --blocks /data/run4/step2/blocks --binary-u U/build/leansol \\
      --binary-a A/build/leansol --binary-b B/build/leansol --out /data/h2h [--count 1000] [--rounds 3]
"""

import argparse
import csv
from pathlib import Path
import shlex
import shutil
import socket
import statistics
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import bed1b  # noqa: E402
from bed1b import Cell, Pass, pct, row, COLUMNS, start_of, chain, advertised, LEANC_FLAGS_B, FORK  # noqa: E402
from testbed import offline, copy_mode  # noqa: E402

RUN5 = ["--workers", "7", "--worker-spin-us", "0", "--blake3", "native", "--store-hints"]
BEST = RUN5 + FORK + ["--warm-code"]
TIMING = ["--timing"]  # (every cell, every build: the per-block lines)
RECORDS = ("verified.bin", "warm-programs.bin", "warm-code.bin")
BANK_NOTE = ("build U resumes from a copy whose live/bank.bin was rewritten from LSBANK02 (ours) to LSBANK01 "
             "(upstream's): the same slot, hashes, lattice hash, supply, height and recent blockhashes, without ours' "
             "two counters. So upstream starts with a fee of 5000 lamports a signature (mainnet's) and an empty status "
             "cache (it does not read live/processed-SLOT.bin): a block repeating a transaction of the 151 before "
             "would differ in it, and its MATCH would say so")


def cells():
    return [
        Cell("U0", "U", [], "compare", "upstream as it ships (its service: no flags, one process)"),
        Cell("U7", "U", ["--workers", "7"], "compare", "upstream at its fastest offline setting (README: --workers)"),
        Cell("A0", "A", [], "compare", "ours, defaults (flags off): pairs with U0"),
        Cell("A7", "A", ["--workers", "7"], "compare", "ours, only --workers 7: pairs with U7 (the code alone)"),
        Cell("S1", "A", RUN5, "compare", "ours with bed 1's proven set (run 5's settings)"),
        Cell("BC", "B", BEST, "compare", "ours, best so far, no records (a first start)"),
        Cell("BP", "B", BEST, "compare", "ours, best so far, records primed on the same blocks (upper bound)"),
    ]


def bank01(state):
    """Rewrites STATE/live/bank.bin (a copy) from LSBANK02 to LSBANK01; leaves an LSBANK01 file as it is."""
    path = state / "live/bank.bin"
    b = path.read_bytes()
    if b[:8] == b"LSBANK01":
        return
    if b[:8] != b"LSBANK02" or len(b) < 2168 or (len(b) - 2168) % 32:
        raise ValueError(f"{path}: not an LSBANK02 bank file ({len(b)} bytes)")
    path.unlink()  # (a reflinked copy: write a new file, never through to the original's blocks)
    path.write_bytes(b"LSBANK01" + b[8:2152] + b[2168:])


class Timed(Pass):
    """bed1b's pass, and when block 1 began: its line's arrival less its own time."""

    def line(self, line, sampler):
        had = len(self.slots)
        super().line(line, sampler)
        if had == 0 and len(self.slots) == 1:
            self.first_at = time.monotonic() - self.launched - self.durations[0] / 1000

    def run(self):
        self.launched, self.first_at = time.monotonic(), None
        return super().run()


H2H_COLUMNS = COLUMNS + ["startup_s", "p50_rest", "p90_rest", "p99_rest", "sum_ms"]


class Bed(bed1b.Bed):
    def __init__(self, args):
        super().__init__(args)
        self.binary = {"U": args.binary_u, "A": args.binary_a, "B": args.binary_b}

    def fresh(self, work, extra=None, build="A"):
        state = super().fresh(work, extra)
        if build == "U":
            bank01(state)
        return state

    def record(self, cell, rnd, name, p):
        r = row(cell, rnd, name, p, self.out)
        rest = p.durations[20:]
        r += [f"{p.first_at:.2f}" if p.first_at is not None else "", pct(rest, 50), pct(rest, 90), pct(rest, 99),
              sum(p.durations)]
        self.writer.writerow(r)
        self.tsv.flush()
        self.rows.append(r)
        print(f"{cell.name:3} {cell.build} r{rnd} {name:9} {r[5]:8} blocks {r[6]} MATCH {r[7]} startup {r[-5]} s "
              f"p50 1-20/rest {r[11]}/{r[-4]} ms p99 {r[19]} wall {r[10]} s pss peak {r[24]} MiB", flush=True)
        for slot, h in p.worked.items():
            if slot not in self.reference:
                self.reference[slot] = h
                self.ref_file.write(f"{slot}\t{h}\n")
        self.ref_file.flush()
        if p.problem:
            self.failed.append(f"{cell.name} {name} round {rnd}: {p.problem}")
            self.stopped.add(cell.name)

    def replay(self, cell, state, blocks, n, where):
        args = ["--state", str(state), "--blocks", str(blocks), "--count", str(n)] + (["--resume"] if self.resume else [])
        return Timed(self.binary[cell.build], args + TIMING + cell.flags, where, self.timeout(n),
                     self.args.sample_every, reference=self.reference).run()

    def prime(self, cell, work):
        n = self.args.count
        state = self.fresh(work, build=cell.build)
        blocks = self.selected(work, self.chain[:n])
        p = self.replay(cell, state, blocks, n, self.out / cell.name / "prime")
        if not p.problem and p.matches != n:
            p.problem = f"{p.matches} MATCH of {n}"
        self.record(cell, 0, "prime", p)
        files = []
        if not p.problem:
            keep = self.out / cell.name / "prime" / "files"
            keep.mkdir()
            for name in RECORDS:
                src = state / "replay" / name
                if not src.is_file():
                    self.failed.append(f"{cell.name} prime: no {name} written")
                    self.stopped.add(cell.name)
                    files = None
                    break
                shutil.copy2(src, keep / name)
                files.append(keep / name)
        shutil.rmtree(state.parent)
        shutil.rmtree(blocks)
        return files if not p.problem else None

    def measured(self, cell, rnd, n, work, name, extra):
        state = self.fresh(work, extra, build=cell.build)
        blocks = self.selected(work, self.chain[:n])
        p = self.replay(cell, state, blocks, n, self.out / cell.name / name)
        if not p.problem and (p.matches != n or len(p.slots) != n or p.slots != self.chain[:n]):
            p.problem = f"{p.matches} MATCH, {len(p.slots)} blocks of {n}"
        self.record(cell, rnd, "measured", p)
        shutil.rmtree(state.parent)
        shutil.rmtree(blocks)

    def run(self, plan):
        a = self.args
        self.start, self.resume = start_of(a.state)
        self.chain, forks, hole = chain(a.blocks, self.start)
        print(f"state at slot {self.start}{' (live checkpoint: --resume)' if self.resume else ''}; "
              f"{len(self.chain)} blocks on its chain without a hole ({forks} fork files passed over"
              f"{f'; hole at slot {hole[0]}, built on {hole[1]}' if hole else ''})", flush=True)
        if not self.resume:
            raise ValueError("the state holds no live/bank.bin: this bed starts from a live checkpoint")
        if len(self.chain) < a.count:
            raise ValueError(f"only {len(self.chain)} blocks on the chain, fewer than --count {a.count}")
        uses_u = any(c.build == "U" for c in plan)
        if uses_u:
            print(f"bank.bin: {BANK_NOTE}", flush=True)
            (self.out / "bank-note.txt").write_text(BANK_NOTE + "\n")
        self.mode = copy_mode(a.state, self.out, a.allow_slow_copy)
        work = self.out / "work"
        work.mkdir()
        self.rows = []
        with (self.out / "results.tsv").open("x") as self.tsv, (self.out / "reference.tsv").open("x") as self.ref_file:
            self.writer = csv.writer(self.tsv, delimiter="\t", lineterminator="\n")
            self.writer.writerow(H2H_COLUMNS)
            files = {c.name: self.prime(c, work) for c in plan if c.name == "BP"}
            for rnd in range(1, a.rounds + 1):
                k = (rnd - 1) % len(plan)
                for cell in plan[k:] + plan[:k]:
                    if cell.name not in self.stopped:
                        self.measured(cell, rnd, a.count, work, f"round-{rnd}", files.get(cell.name))
        summary(self.rows, self.out / "summary.tsv")
        shutil.rmtree(work)
        if uses_u:
            print(f"bank.bin: {BANK_NOTE}", flush=True)
        if self.failed:
            print("STOPPED CELLS:\n  " + "\n  ".join(self.failed), flush=True)
            return 1
        print("every pass MATCH", flush=True)
        return 0


def summary(rows, path):
    by = {}
    for r in rows:
        if r[3] != "prime":
            by.setdefault((r[0], r[1], r[4]), []).append(r)
    k = {c: i for i, c in enumerate(H2H_COLUMNS)}
    cols = ["startup_s", "p50_1_20", "p90_1_20", "p99_1_20", "p50_rest", "p90_rest", "p99_rest", "p50_all", "p99_all",
            "sum_ms", "wall_s", "cpu_s", "pss_peak_mib", "pss_mean_mib"]
    with path.open("x") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(["cell", "build", "flags", "passes", "ok", "match"] + cols)
        for (cell, build, flags), rs in by.items():
            def med(c):
                vals = [float(r[k[c]]) for r in rs if r[k[c]] != ""]
                return f"{statistics.median(vals):.1f}" if vals else ""
            w.writerow([cell, build, flags, len(rs), sum(r[5] == "ok" for r in rs), sum(int(r[7]) for r in rs)]
                       + [med(c) for c in cols])


def arguments():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--state", type=Path, help="run 4's state-pre (a live checkpoint), never written: each pass copies it")
    p.add_argument("--blocks", type=Path, help="run 4's blocks (step2/blocks), never written")
    p.add_argument("--binary-u", type=Path, help="upstream's HEAD: its own make")
    p.add_argument("--binary-a", type=Path, help="ours: make")
    p.add_argument("--binary-b", type=Path, help=f'ours: make LEANC_FLAGS="{LEANC_FLAGS_B}"')
    p.add_argument("--out", type=Path, help="a new directory, on the state's file system (reflink copies)")
    p.add_argument("--cells", default="", help="cell names to run, comma-separated (default: all)")
    p.add_argument("--count", type=int, default=1000, help="blocks per pass, from the state's next (default 1000)")
    p.add_argument("--rounds", type=int, default=3, help="interleaved rounds (default 3)")
    p.add_argument("--sample-every", type=float, default=10, help="seconds between memory samples (default 10)")
    p.add_argument("--timeout-base", type=int, default=900, help="seconds every pass may take, plus ... (default 900)")
    p.add_argument("--timeout-ms-per-block", type=int, default=2500, help="... this many ms a block (default 2500)")
    p.add_argument("--allow-slow-copy", action="store_true", help="full state copies where reflinks fail (dev box)")
    p.add_argument("--plan", action="store_true", help="print the cells, run nothing")
    args = p.parse_args()
    if not args.plan and None in (args.state, args.blocks, args.binary_u, args.binary_a, args.binary_b, args.out):
        p.error("--state, --blocks, --binary-u, --binary-a, --binary-b and --out are required")
    if min(args.count, args.rounds) < 1 or args.sample_every <= 0:
        p.error("counts, rounds and the sample interval must be positive")
    return args


def main():
    args = arguments()
    plan = cells()
    if args.cells:
        wanted = args.cells.split(",")
        unknown = set(wanted) - {c.name for c in plan}
        if unknown:
            raise ValueError(f"unknown cells: {' '.join(sorted(unknown))}")
        plan = [c for c in plan if c.name in wanted]
    if not args.plan and {n for _, n in socket.if_nameindex()} != {"lo"}:
        # (again, in a network namespace holding only loopback)
        try:
            return offline([sys.executable, str(Path(__file__).resolve()), *sys.argv[1:]]).returncode
        except subprocess.CalledProcessError as error:
            return error.returncode
    for c in plan:
        print(f"cell {c.name:3} build {c.build}  {shlex.join(TIMING + c.flags):110} [{c.question}]")
    print(f"{args.rounds} interleaved rounds of {args.count} blocks; cell BP primed by one pass of the same blocks")
    if args.plan:
        return 0
    args.out = args.out.resolve()
    args.out.mkdir(parents=True, exist_ok=True)
    if any(args.out.iterdir()):
        raise ValueError(f"{args.out} is not empty")
    for build in sorted({c.build for c in plan}):
        binary = getattr(args, f"binary_{build.lower()}").resolve(strict=True)
        setattr(args, f"binary_{build.lower()}", binary)
        missing = advertised(binary, TIMING + [f for c in plan if c.build == build for f in c.flags] + ["--resume"])
        if missing:
            raise ValueError(f"build {build} ({binary}) does not advertise {' '.join(missing)}")
    args.state, args.blocks = args.state.resolve(strict=True), args.blocks.resolve(strict=True)
    return Bed(args).run(plan)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"h2h: {error}")
