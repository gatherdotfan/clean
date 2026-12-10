# Testing the client on EC2

Three steps, each to be passed before the next. **Only step 1 may be run now.** Steps 2 and 3 connect
to live networks and wait until the project owner lifts the no-live-network rule.

| step | what | network | files |
|---|---|---|---|
| 0 | prepare a fresh instance | Ubuntu mirrors and GitHub only | [`setup.sh`](setup.sh) |
| 1 | tests, proofs and benchmarks on real hardware | **none**: loopback only | [`step1-offline.sh`](step1-offline.sh), [`bench.py`](bench.py), [`bench/`](bench/) |
| 2 | follow mainnet, compare bank hashes, no voting (**not yet**) | mainnet, receive-only | [`step2.md`](step2.md), [`step2-follow.sh`](step2-follow.sh) |
| 3 | vote on testnet (**not yet**) | testnet | [`step3.md`](step3.md) |

The VM the client is developed in emulates x86-64, so the client's fast paths have never run there at
their real speed: SHA-NI for proof of history, AVX-512 for BLAKE3 and the lattice hash, and the JIT.
Step 1 measures them on real hardware.

## The instance

- **Type.** x86-64 with local NVMe: i4i.8xlarge (32 vCPU, Ice Lake, 256 GiB, 2 × 3.75 TB NVMe), at
  about $2.75 an hour on demand in us-east-1. Step 1 alone runs on anything x86-64 with SHA-NI and
  AVX-512, for example c6i, m6i or i4i (Intel Ice Lake or later) or c7a or m7a (AMD Zen 4). Step 2
  needs about 210 GB for the accounts store, so it needs local NVMe. Not Graviton: the client is
  x86-64 machine code.
- **Image.** Ubuntu 24.04 LTS (or 22.04), x86-64.
- **Security group.** For steps 0 and 1: SSH from your address only. Open UDP 8001 only for step 2.
- **Instance store is ephemeral.** Stopping the instance erases it. A reboot does not. Copy the
  results off before stopping.

## Dev-box disk usage

Run `deploy/ec2/dev-box-hygiene.sh` on the dev box for a tab-separated inventory of the directories
under `~/w` and `~/scratch`. Each row shows allocated bytes and the newest modification time in the
tree (UTC), including hidden files. Symlinks are not followed. Git rows include the branch, HEAD commit
and its ancestry in the displayed local ref. The report uses the last recorded `origin/main`, falling
back to the checkout's `main`. An `unknown` result means the available refs or history could not settle
the question. The report runs offline and writes its table to standard output.

## Step 0: setup

```sh
git clone <this repository> lean-client && cd lean-client
sudo deploy/ec2/setup.sh
```

The script does five things:

1. Formats the instance-store NVMe and mounts it on `/var/lib/leansol`, as RAID 0 if there are several
   disks. It refuses a disk that already holds a filesystem unless you set `FORCE=1`. The mount is not
   added to fstab.
2. Sets the kernel up as the client expects:
   - io_uring allowed, since it is how the node moves datagrams;
   - larger socket buffers, as a precaution;
   - normal overcommit, so the JIT can map its 256 GiB code file, which is shared and not reserved;
   - 1,048,576 open files for the test user;
   - no huge pages, because the client asks for none.
3. Installs elan, the official Lean toolchain manager. `lake` then fetches the version in `lean-toolchain`.
4. Runs `make`.
5. Prints the processor features the client detects (`Fast.cpuBits`), for example:

```
cpuBits=... sha=true wide=true ifma=true quick=true anyShift=true compiled=true jit=true
```

- `sha`: SHA-NI and AVX2.
- `wide`: AVX-512 F, BW, DQ and VL.
- `ifma`: AVX-512 IFMA.
- `anyShift`: BMI2.
- `jit`: the code reservation was granted.

Any `false` on an instance that should have the feature is a finding.

## Step 1: offline

```sh
deploy/ec2/step1-offline.sh               # REPS=5 by default; asks for sudo once
```

The script starts itself again in a new network namespace that holds only `lo`, as the same user. It
then checks that `lo` is the only interface before running anything, and runs these:

1. `make test`.
2. `make proofs`: the theorems, checked by the official toolchain, with the axioms each rests on.
3. `make lean-gaps`: every Lean file the client is built from, type-checked by the official toolchain.
4. The crypto probe, `REPS` times: per-operation microseconds for ed25519 verification, 20,000 PoH
   hashes, 20,000 SHA-256 compressions, a 2 KiB BLAKE3 output and a 200-signature root.
5. The snapshot-load probe, once: the test snapshot streamed 20 times through the stages of
   `leansol snapshot`'s parent process (Zstandard alone, then joining buffers, tar and account
   records, choosing shards, writing to pipes), each stage's best of three and what it adds.
6. The `bench.py` workloads, `REPS` times each, the same ones as the VM benchmark of 2026-12-03:
   - a mainnet block (203 signatures);
   - the test snapshot with 1, 4 and 16 workers;
   - ten account lookups;
   - the transaction and AMM examples.

Results go in `/var/lib/leansol/results/step1-<time>/`:

- `results.txt`: one line for each step, with its exit code and time, the CPU bits, the crypto
  figures and the median times;
- one log for each step;
- `system.log`: lscpu, memory and disks;
- `bench.jsonl`: every run.

For a fresh **offline test bed**, run `sudo FS=xfs deploy/ec2/setup.sh` before staging the saved state.
This formats the instance store with XFS reflinks enabled. Keep `state-pre` and the sweep output on
that same mount so each replay cell can clone the state. Live runs use ext4 by default. If the data
directory is already mounted, setup reuses its filesystem.

Copy the directory off the instance. The VM figures to compare against are in the benchmark report.

## Run-4 offline test bed

On the Linux test bed, inspect the installed binary and its planned cells before staging data.

```sh
deploy/ec2/testbed.sh --dry-run
deploy/ec2/testbed.sh --input /data/run4 --first FIRST_SLOT --last LAST_SLOT --out /data/sweep-1
```

The coverage check reads the top-level, replay and snapshot help screens in a loopback-only namespace. An advertised replay or snapshot flag must appear in a cell or in `testbed-excluded.txt`. A new flag blocks the sweep before it reads S3 or creates output. `--allow-uncovered` runs the existing cells and still prints the gaps. The top-level node flags are informational. The report lists flags due on the next live run. Current builds accept `--warm` and `--certs-aside` offline, but only a live run exercises their behavior.

Stage the starting store under `state-pre/`, the selected `SLOT.block` files under `step2/blocks/`, and one matching full and incremental `.tar.zst` pair under `archive/`. Without `--input`, the script reads individual objects under the run4 S3 prefix using the keys in `step2/upload.log`. If tonight's archive keys are absent from that log, give `--full-key archive/snapshot-SLOT-HASH.tar.zst` and `--incremental-key archive/incremental-snapshot-BASE-SLOT-HASH.tar.zst`, or supply a complete local key list with `--manifest`. No bucket listing is needed.

Use a new output directory on the same reflink-capable filesystem as the starting state. The sweep probes a real clone from `state-pre` to the output, reports the filesystem and checks the XFS reflink setting when available. `--allow-slow-copy` permits a full state copy per replay cell if that probe fails.

Replay varies one setting per comparison. Worker settings use seven workers as their control. Accuracy cells enable the corresponding feature and stop the sweep at the first discrepancy. Every cell starts from a fresh state copy. `results.tsv` records slot range, bank-hash matches, per-block percentiles, phase sums, maximum individual RSS and CPU by process.

A reflinked copy is a new file with nothing in the page cache, so every cell reads the store from the disk at first, as a node does after a reboot: the first few hundred blocks are slower, and they make up most of the slowest 1%. `--warm-cells 1,4` (or `all`) also measures the cells named warm, as a node that has been running reads its store: each runs again on a fresh copy whose files are first read once into the page cache. Its row says `warm` in `page_cache` (the others `cold`), its log is in `cell-NNNN-warm/`, and both rows' p50/p90/p99 are printed as they finish. Under `--timing`, each block's line on its longest transaction (its program and signature) and, with workers, its longest chain of transactions that wait one on another, tells a block that waited on one transaction or one chain apart from one that waited on the workers. The `--store-hints` cells (without workers, and with `--workers 7`) ask the kernel, before each block runs, to start reading every not-held account the block names, all at once; their `store hints` lines say how many each block asked for. Measured cold and warm, they show how much of the cold start was reads waiting one after another.

Each snapshot cell loads the full archive and applies its incremental to that same store. Both stages must match the corresponding default load, including the verified lattice hash, account logs, manifest and searchable index entries. Independent loads choose different index seeds. Verification compares the entries each seed makes searchable. `snapshots.tsv` reports wall time, total user and system CPU and the largest individual process peak RSS per stage. Store comparison time is outside those measurements.

## Test bed 1b: fixed cells

`deploy/ec2/bed1b.py` runs the cells of a bed that compares builds and sets of flags rather than one factor at a time
(runs/bed1b-plan.md): build A (`make`) and build B (`make LEANC_FLAGS=...`), each cell a build and flags beyond one
baseline, with interleaved rounds, priming passes for `--verified-record`, `--warm-programs` and `--warm-code`,
restart cells (`--live` stopped with SIGTERM and started again from its save; in 8AW and 8BW each segment starts
with the warm-code record the one before wrote, made on other blocks than its own) and a long cell with memory
sampled. `--plan` prints
the cells and passes; `--help` says what each pass checks and writes. Every replay runs under `timeout`, in a
loopback-only namespace, on a fresh copy of the state, and stops its cell at the first bank hash that differs.

```sh
deploy/ec2/bed1b.py --plan
deploy/ec2/bed1b.py --state /var/lib/leansol/run4/state-pre --blocks /var/lib/leansol/run4/step2/blocks \
  --binary-a ~/A/build/leansol --binary-b ~/B/build/leansol --out /var/lib/leansol/bed1b
```

## Head-to-head: upstream's build against ours

`deploy/ec2/h2h.py` (the plan: runs/research/h2h-plan.md, kept out of the repo) replays the same blocks from the same state with three builds:
U, upstream's HEAD built with its own Makefile and checked-in compiler; A, ours (`make`); B, ours with bed 1b's
`LEANC_FLAGS`. Seven cells: U0 and U7 (upstream with no flags, and with `--workers 7`), A0 and A7 (ours the same
way), S1 (ours with run 5's settings), BC and BP (build B with every flag so far, without and with records primed
on the same blocks). Interleaved rounds, the order rotated each round; each pass on a fresh copy of the state, in a
loopback-only namespace, under `timeout`. A cell stops at the first footer that does not MATCH, or the first slot
whose worked bank hash differs from the one another build worked out. `results.tsv` adds startup (launch to the start
of block 1) and blocks 21 to the end to bed 1b's columns.

**The bank.bin conversion.** Upstream reads the same store, log of changes, stake files and block files as ours,
but only an `LSBANK01` bank.bin; ours writes `LSBANK02`, which adds two counters (lamports per signature and
signatures). Every copy given to build U has its bank.bin rewritten to `LSBANK01` with everything else kept; the
state given is never written. Two effects, said at the run's start and end and in `OUT/bank-note.txt`: upstream
starts with a fee of 5000 lamports a signature (mainnet's), and with an empty status cache, since it does not read
`live/processed-SLOT.bin`. A block repeating a transaction of the 151 before it would differ there, and its MATCH
would say so.

```sh
deploy/ec2/h2h.py --plan
deploy/ec2/h2h.py --state /var/lib/leansol/run4/state-pre --blocks /var/lib/leansol/run4/step2/blocks \
  --binary-u ~/U/build/leansol --binary-a ~/A/build/leansol --binary-b ~/B/build/leansol --out /var/lib/leansol/h2h
```
