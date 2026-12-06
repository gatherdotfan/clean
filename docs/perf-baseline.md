# Performance baseline: EC2 runs of 2026-12-04 and 2026-12-05

The numbers to compare any optimization against. Re-measure on the same instance type with the same
command, and compare medians.

There have been three runs, on the same instance types:
- **Run 3** (2026-12-05, 01:56–05:46 UTC, code 999544c) is the current baseline. It follows below, and compares against run 2.
- **Run 2** (2026-12-04, 17:15–19:25 UTC, code 489dca1) comes after it, unchanged. Run 2 compares against run 1.
- **Run 1** (2026-12-04, 09:00–14:05 UTC, code 2dda760) comes last, unchanged.

Each run is a single measurement, except where a table says it took several rounds.

## Run 3 (main 999544c)

**Code:** main 999544c. Its additions since run 2:
- the two array-copy fixes found in run 2's profile: the touched-accounts table (#145) and the block cost tracker (#144);
- the fetch dispatch (#141, #142);
- the 12 findings of the code review, fixed in #148–#167;
- ten speed changes, each measured on its own before merging (#168–#177):
  - block decoding (#168);
  - stopping the answer poll once an answer is seen (#169);
  - the footer per account (#170);
  - placing accounts for cross-program calls (#171);
  - 4-byte tags in the held-accounts table (#172);
  - writing worker messages straight into the ring (#173);
  - looking up programs only among loader-owned accounts (#174);
  - the planner returning the writers it already has (#175);
  - clocks through the vDSO (#176);
  - presizing the lattice hash staging (#177).

**Machine:** step 2 only, on the same i4i.8xlarge (2 local NVMe as RAID 0) with the same Xeon Platinum 8375C. The offline checks ran on a c7i.4xlarge dev box instead of a step-1 instance: 123 tests passed and 0 failed, the 15 shell tests passed, and `make proofs` gave 97 theorems.

### Step 2: mainnet, receive-only (i4i.8xlarge)

**Snapshot** (`step2-follow.sh snapshot`):

| Measure | Run 3 | Run 2 |
|---|---|---|
| Full snapshot | slot 477,589,692, 116.9 GiB, 330.8 GiB of account data. 1,574 validators announce it, and none announces another for the slot | 477,439,450, 125.3 GiB |
| Source | 67.213.123.1:8899, the first of the two servers that offered it. A newer full snapshot (477,596,300) was announced, but no server served it | 45.154.33.14:8899 |
| Load and verify | **5,860.2 s** (97.7 min): 1,234,013,130 accounts in 427,131 files; lattice hash and bank hash equal the manifest's | 1,899.8 s |
| Read rate | **20.4 MiB/s** compressed over the whole load. The server set this rate: the loader used ~29% of a core and its socket buffers never filled. The client takes the first server listed and does not compare their speeds | 67.6 MiB/s |
| Store | 206.2 GiB in 16 shards (206.6 GiB after the incremental) | 206.4 GiB |
| Incremental | **applied, verified and stored in 17.6 s**: 303.0 MiB, up to slot 477,628,736 | 9.1 s, 244.2 MiB |
| Behind at the start of `run` | **15,563 slots** at the first executed block. The store was done at 03:40:57, close to the tip, but `run` only started at 04:35 because the operator's watcher missed the end of the snapshot step. Nearly all of the gap is those 55 minutes | ~2,950 when the store was done, 3,937 at the first executed block |

**Follow** (`FETCHERS=96 step2-follow.sh run`, 04:35:23–05:45:19 UTC):

| Measure | Run 3 | Run 2 |
|---|---|---|
| Mainnet slot rate | 4.68 slots/s (tip 477,644,413 → 477,663,367 in 4,050 s) | 4.66 slots/s |
| Catch-up | 15,563 behind at 04:36 → 13,308 at 04:42 → 11,286 at 04:48 → 9,686 at 04:54 → 7,591 at 05:00 → 4,509 at 05:06 → 1,630 at 05:13 → **0 at 05:19**. That is **41 min**, closing ~380 slots a minute | ~3,900 → 16 in ~64 min |
| At the tip | **0–2 slots behind** from 05:17 to 05:45 (28 min), 204–238 ms a block | 0–9 behind for 8 min |
| Executed in all | 35,156 blocks, **every bank hash matching mainnet's**. 5,767 executed before they were final; 6,386 certificates checked | 24,197 |
| ms a block | **catch-up: 90.7 ms on average** (26,337 blocks in 2,388 s; 1-minute samples 70–105 ms). At the tip: 213 ms, keeping pace with the chain | catch-up 174 ms; tip 219 ms |
| Transactions a block | **catch-up 380, at the tip 351**: run 3 ran at 04:35–05:45 UTC, when blocks were ~38% lighter | catch-up 609, at the tip 559 |
| µs a transaction, catch-up | **239.5** (−16%). The main process's own work 142.6 (−38%); the wait for the workers 96.8 (**+79%**) | 285.7; own work 231.5; wait 54.2 |
| Worker time a transaction | 449 µs (the workers' summed time); 1.9 of the 9 workers busy on average | 416 µs; 1.5 busy |
| Where blocks came from | 18,648 from the node (turbine), 16,523 fetched by repair. The larger repair share follows from starting further behind | 20,263 and 3,954 |
| Fetch, ask to found | median of the nonzero 5-second medians 276 ms (p10 116, p90 768) | 1,126 ms (p10 111, p90 2,399) |
| Blocks held, not executed | median 249 during catch-up (never fetch-bound), 1 at the tip | 255 and 2 |
| Rejected blocks | 1: slot 477,654,536, "a transaction in entry 97 has an invalid signature", rejected by both the node and the executor's fetch. Mainnet skipped that slot and the leader's next three (477,654,540's parent is 477,654,535), so the rejection was right | none |
| Upload | 2,715 MB in 70 min, 12,811 repairs served | 1,813 MB in 73 min |
| Stop | `stop` ended the watcher and both processes | the same |

**Where the executor's main process spends its time** (the `phases` lines, summed over every 5-second interval in each state; ms a block in brackets for run 2):

| Phase | Catch-up (>500 behind; 472 intervals, 26,337 blocks) | At the tip (<20 behind; 343 intervals, 8,092 blocks) |
|---|---|---|
| wait (for the workers) | **40.6% · 36.8 ms a block** (33) | 15.0% · 31.9 ms (25) |
| send (transactions to the workers) | 15.8% · 14.3 ms (34) | 5.7% · 12.2 ms (31) |
| lattice | 8.9% · 8.1 ms (11) | 3.5% · 7.5 ms (11) |
| footer | 5.8% · 5.2 ms (15) | 2.5% · 5.3 ms (15) |
| plan | 5.7% · 5.1 ms (10) | 2.2% · 4.7 ms (10) |
| keep (write the accounts) | 5.0% · 4.5 ms (23) | 1.9% · 4.0 ms (23) |
| take (the workers' results) | 5.0% · 4.5 ms (27) | 1.9% · 4.0 ms (27) |
| blocks / cache / close / settle / load | 3.1 / 2.1 / 1.9 / 1.4 / 1.1% | 3.0 / 0.7 / 0.8 / 0.7 / 0.4% |
| certs (finality certificates) | 0.2% | **10.8% · 23.0 ms** (13) |
| sleep (nothing to do) | 0 | 49.4% · 105 ms (36) |

**Machine** (the samples at 04:50:51 during catch-up and 05:40 at the tip):

| Measure | Catch-up | At the tip |
|---|---|---|
| Executor main | 84.3% CPU, 0 major faults/s, 0.4% waiting on disk | 39.5%, 0, 0.1% |
| 9 workers | 670.8% CPU in all (busiest 86.2%) | 207.8% (busiest 28.1%) |
| 96 fetchers | 460.2% CPU in all | 12.4% |
| Disk (md0) | 0.7% util, 0.14 ms a read, 40 reads/s | |
| iowait | 7.4% | 3.1% |

The machine used 49 of 247 GiB at the end.

**Profile** (`step2-follow.sh profile 60` at 04:46, catch-up, and at 05:20, at the tip). The addresses were named as in run 2, with `leanc -m` on the same sources and flags; the rebuilt binary is byte-identical to the one that ran. Self time:

| Main process, catch-up | Main process, at the tip | Busiest worker, catch-up |
|---|---|---|
| RunReplay.step 24.9% | RunReplay.step 16.1% | Ipc.Ring.isEmpty 27.2% |
| Ipc.Ring.isEmpty 12.0% | Bls12381.fmul 10.6% | Parallel.spinPop 17.0% |
| Rt.alloc 6.7% | Rt.alloc 10.0% | Rt.alloc 3.8% |
| Rt.copyBytes 6.1% | Ipc.Ring.isEmpty 8.5% | Rt.copyBytes 3.4% |
| RunReplay.heldAt 4.7% | Rt.copyBytes 4.8% | Sbpf.runProgram 2.9% |
| Parallel.putAt 3.0% | RunReplay.heldAt 4.4% | Rt.baSameAt 2.4% |
| Rt.baEq 2.5% | Rt.free 3.6%, Bls12381.subRaw 3.2%, Bls12381.fadd 2.6% | Rt.free 2.0% |

`Rt.arrUnique` and `Rt.incElems`, 22% of run 2's main process, are gone (#144, #145). So are `Sbpf.findAccount` (#174), the message building in `Parallel.Worker.request` (#173) and `Block.contents` (#168). Most of `RunReplay.step` and `Ipc.Ring.isEmpty` in the main process is the wait for the workers' answers.

### What run 3 shows

- **Catch-up is 16% faster per transaction**, with every bank hash matching. Per block it was 1.9× faster (90.7 ms against 174), but run 3's blocks were ~38% lighter (380 transactions against 609), so compare per transaction. The node caught up 15,563 slots in 41 minutes and held the tip 0–2 behind (median 1, run 2 median 4).
- **The main process's own work fell 38% per transaction** (232 → 143 µs; per block ~141 → ~54 ms). Per transaction: send −32%, take −74%, keep −69%.
- **The limit has moved to the workers.** The main process now waits for them 41% of the time. The wait per transaction rose 79% (54 → 97 µs) and gives back most of what the main process saved. Only ~1.9 of the 9 workers are busy on average. So the next gains are on the worker side: transaction execution, or more of it in parallel. Even the busiest worker spends ~44% of its time spinning on its ring. That points at the dependencies between a block's transactions, or at how the work is handed out, rather than at worker CPU. It is not measured yet.
- **At the tip, the pace is the chain's** (213 ms a block against 214 in run 2), but run 3 sits closer to it and works less. Its active time is 108 ms a block (178 in run 2), and it sleeps the rest. Two costs a block rose. Finality certificates went 13 → 23 ms: each one costs the same ~30 ms, but run 3 executes 71% of blocks before they are final (23% in run 2), so it checks 0.78 certificates a block against 0.43. BLS12-381 field arithmetic (`fmul`, `subRaw`, `fadd`) is ~16% of the main process there. The wait for the workers went 25.5 → 31.9 ms, with 37% fewer transactions a block.
- **The snapshot download depends on the server.** The client takes the first server listed and does not compare their speeds. This time that server gave 20 MiB/s against 68 in run 2, and the load took 98 minutes against 32.

### Costs of run 3

| Item | Approx. |
|---|---|
| i4i.8xlarge, ~3.85 h (55 min of it idle, see above) | ~$10.60 |
| Upload, ~2.7 GB | ~$0.25 |

## Run 2 (main 489dca1)

**Code:** private/main 489dca1, with #122–#138 merged. Its additions since run 1:
- E6, the fetch deadline (#127);
- per-phase timing, fault and fetch lines, and machine samples (#125, #126, #128);
- incremental snapshots (#129, #132, #133);
- the snapshot unpacker child and the faster zstd decoder (#131, #134);
- wNAF ed25519 verification (#135).

The ed25519 field comparison also built main with #136 merged on top, locally (deb655b). #136 has since merged.

**Machines:** the same types as run 1:
- **Step 1:** c6id.4xlarge.
- **Step 2:** i4i.8xlarge, with 2 local NVMe as RAID 0 (6.8 TB).

Both have the Xeon Platinum 8375C at 2.90 GHz with `sha=true wide=true ifma=true quick=true anyShift=true compiled=true jit=true` (SHA-NI, AVX-512 F and IFMA).

### Step 1: offline (c6id.4xlarge, network namespace with only lo, `step1-offline.sh`, REPS=5)

| Suite | Run 2 | Run 1 |
|---|---|---|
| `make test` | 111 passed, 0 failed, 44 s | 107 passed, 37 s |
| `make proofs` | 97 theorems, standard axioms only, 39 s | 97, 38 s |
| `make lean-gaps` | no sorry, axiom or native_decide, 68 s | 61 s |

**Crypto** (`deploy/ec2/bench/crypto.lean`; the five rounds agree within ±1 µs):

| Operation | Run 2 | Run 1 | Change |
|---|---|---|---|
| ed25519 verify | **366 µs** | 483 µs | −24% (#135, wNAF) |
| ed25519 verify, main + #136 (five 51-bit limbs) | **316 µs** | | another −14%. Five interleaved runs: main 365–368, with #136 315–317, the same `ok=512580` |
| PoH, 20,000 SHA-256 | 8,164–8,174 µs | 8,094 µs | unchanged |
| SHA-256 compression ×20,000 (reference path) | 31,369–31,577 µs | 31,013 µs | unchanged |
| BLAKE3 XOF, 2,048 bytes | 3 µs | 3 µs | |
| Signature Merkle root of 200 | 297–300 µs (289–293 with #136) | 294 µs | |

**Workloads** (`deploy/ec2/bench.py`, median of 5, all ok):

| Workload | Run 2 median (min–max) | Run 1 median |
|---|---|---|
| block (verify a mainnet block, 203 signatures) | **87.1 ms** (86.9–88.3) | 112.8 ms |
| snapshot_w1 | 33.3 ms (33.1–33.4) | 39.8 ms |
| snapshot_w4 | 27.1 ms (26.9–27.4) | 33.9 ms |
| snapshot_w16 | 27.1 ms (26.9–28.5) | 34.0 ms |
| account_lookup_x10 | 2.5 ms | 2.5 ms |
| tx_example | 2.8 ms | 2.8 ms |
| amm_example | 72.4 ms | 71.7 ms |

**Snapshot-load stage probe** (`deploy/ec2/bench/snapload.lean`, #130). It loads a 386,729-byte archive (1,885,696 bytes and 304 accounts unpacked) 20 times. Each row adds one stage to the one above:

| Stages up to | Time | Unpacked rate | Added by the stage |
|---|---|---|---|
| zstd | 258 ms | 145 MB/s | +258 ms |
| rebuf | 260 ms | 144 MB/s | +1 ms |
| tar | 258 ms | 145 MB/s | −1 ms |
| route | 265 ms | 142 MB/s | +6 ms |
| pipe | 277 ms | 135 MB/s | +12 ms |

zstd decoding is 93% of the pipeline.

### Step 2: mainnet, receive-only (i4i.8xlarge)

**Snapshot** (`step2-follow.sh snapshot`):

| Measure | Run 2 | Run 1 |
|---|---|---|
| Full snapshot | slot 477,439,450, 125.3 GiB, 330.7 GiB of account data. 144 validators announce it, and none announces another for the slot | 477,364,354, 125.1 GiB |
| Load and verify | **1,899.8 s** (31.7 min): 1,241,350,427 accounts in 255,756 files; lattice hash, supply and data all equal the manifest's | 2,991 s |
| Read rate | **67.6 MiB/s** compressed over the whole load | 42.8 MiB/s |
| CPU | the unpacker child (#134) at ~83% of a core; the 16 workers at ~23% each; machine 67% idle | parent ~93%, workers ~12% |
| Network | 74 MiB/s received | 48 MiB/s |
| Store | 206.4 GiB in 16 shards | 206.1 GiB |
| Incremental | **applied, verified and stored in 9.1 s**: 244.2 MiB, slot 477,464,271, 1,737,136 accounts. The first one offered was built on another full snapshot and was refused | none (not supported) |
| Behind at the start of `run` | **~2,950 slots** when the store was done, 3,937 at the first executed block | ~20,400 |

**Follow** (`FETCHERS=96 step2-follow.sh run`, 18:04:54–19:18:16 UTC):

| Measure | Value |
|---|---|
| Mainnet slot rate | 4.66 slots/s (tip 477,468,082 → 477,488,375 in 4,354 s) |
| Catch-up | 3,935 slots behind at 18:06 → 3,205 at 18:12 → 3,516 at 18:18 (heavy blocks) → 2,664 at 18:32 → 1,645 at 18:42 → 466 at 18:54 → **16 at 19:09**, 21,640 blocks executed by then |
| At the tip | **0–9 slots behind** from 19:09 to 19:17, 186–321 ms a block |
| Executed in all | 24,197 blocks, **every bank hash matching mainnet's**. 601 executed before they were final; 1,230 certificates checked |
| ms a block | catch-up: 174 ms on average (5.75 blocks/s); 2-minute samples ranged 116–354 ms. At the tip: 219 ms (4.57 blocks/s, keeping pace with the chain) |
| Where blocks came from | 20,263 from the node (turbine), 3,954 fetched by repair |
| Fetch, ask to found | median of the nonzero 5-second medians 1,126 ms (p10 111, p90 2,399). It was 32–33 s in the first minute, when the backlog was asked all at once (main's dispatch, before #141) |
| Blocks held, not executed | median 255 during catch-up (never fetch-bound), 2 at the tip |
| Upload | 1,813 MB in 73 min (~1.5 GB/h), 19,368 repairs served. Run 1: ~8 GB/h |
| Stop | `stop` ended the watcher and both processes (#123). State saved at slot 477,488,501 |

**Where the executor's main process spends its time** (the `phases` lines, summed over every 5-second interval in each state):

| Phase | Catch-up (>500 behind; 605 intervals, 17,732 blocks) | At the tip (<20 behind; 112 intervals, 2,607 blocks) |
|---|---|---|
| send (transactions to the workers) | 19.4% · 34 ms a block | 14.3% · 31 ms |
| wait (for the workers) | 19.0% · 33 ms | 11.6% · 25 ms |
| take (the workers' results) | 15.7% · 27 ms | 12.4% · 27 ms |
| keep (write the accounts) | 13.5% · 23 ms | 10.6% · 23 ms |
| footer | 8.6% · 15 ms | 7.1% · 15 ms |
| lattice | 6.4% · 11 ms | 5.2% · 11 ms |
| plan | 6.0% · 10 ms | 4.5% · 10 ms |
| blocks / cache / close / load / settle | 3.4 / 1.7 / 1.7 / 1.2 / 1.0% | 3.7 / 1.2 / 1.3 / — / —% |
| certs (finality certificates) | ~0 (blocks are final already) | 6.0% · 13 ms |
| sleep (nothing to do) | ~0 | 16.4% · 36 ms |

**Machine** (the samples at 18:15:19 during catch-up and 19:17:48 at the tip):

| Measure | Catch-up | At the tip |
|---|---|---|
| Executor main | 90.7% CPU, 0 major faults/s, 0.3% waiting on disk | 76.4%, 0, 0.2% |
| 9 workers | 631.5% CPU in all (busiest 87.0%) | 455.3% (busiest 62.2%) |
| 96 fetchers | **535.2% CPU in all** | 19.6% |
| Disk (md0) | 0.5% util, 0.12 ms a read, 28 reads/s | 0.3%, 0.11 ms, 19 reads/s |
| iowait | 9.9% | 3.3% |

**Memory** (18:18 UTC): the executor's main process held 8.6 GB of its own plus 33.5 GB of mapped store (file pages, which make up most of the RSS growth: the summed RSS went from 54.6 to 93.9 GB). Its 105 children together held 30.8 GB of their own. The machine used 51 of 247 GiB at the end.

**Profile** (`step2-follow.sh profile 60`, perf on the executor's main process and its busiest worker). The build has no symbols, so the addresses were named with `leanc -m` on the same sources and flags, which gives a byte-identical binary. Self time:

| Main process, catch-up (18:14) | Main process, at the tip (19:12) | Busiest worker, catch-up |
|---|---|---|
| Rt.arrUnique 13.6% | Rt.arrUnique 14.4% | Ipc.Ring.isEmpty 34.7% |
| RunReplay.step 13.1% | Rt.alloc 8.1% | Parallel.spinPop 17.2% |
| Rt.incElems 8.3% | RunReplay.step 7.0% | Rt.alloc 3.2% |
| Rt.alloc 5.4% | Rt.incElems 6.4% | Rt.copyBytes 2.4% |
| Sbpf.accountAt 4.7% | Sbpf.accountAt 5.4% | Sbpf.runProgram 2.0% |
| Ipc.Ring.isEmpty 4.7% | Aes.encrypt 3.9% | Sbpf.findAccount 1.5% |
| Rt.copyBytes 3.5% | Rt.copyBytes 3.6% | Rt.free 1.5% |

Two callers make up most of `Rt.arrUnique` and `Rt.incElems`, which are whole-array copies made because the array was shared at the moment it changed:
- 86% of `arrUnique` comes from `Sbpf.accountLinkGrowing` in `RunReplay.step`: the 512 KB touched-accounts table, copied for each account a block changes.
- 99% of `incElems`, plus 10% of `arrUnique`, comes from `Leader.Tracker.add`: the block cost tracker, copied for each transaction.

Both are fixed after this run, in #145 and #144, so run 2's build still has them. The worker spends 52% of its time idle, spinning on its ring.

### What run 2 shows

- **The node reaches the mainnet tip and holds it.** From an incremental snapshot it started ~3,900 slots behind, caught up in ~64 min, and stayed 0–9 behind, with every bank hash matching. In run 1 it never got closer than ~20,000.
- **The executor's main process is the limit.** It runs at ~91% of a core while catching up. Fetching is not the limit: 255 blocks were waiting on average, and most blocks come from the node. Disk is not the limit either: no major faults, the store sits in the page cache, and disk util is 0.5%. The workers are about half idle, waiting on the main process.
- **The largest structural cost** is moving work to and from the workers: send, wait, take and keep come to about 68% of the main process's time while catching up. Footer and lattice at block end come to ~15%.
- **The array copies** (`arrUnique` and `incElems` alone are ~22% of the main process, with more in `alloc` and `copyBytes`) were a defect rather than a design limit, and are fixed in #144 and #145.
- **ed25519 is now 316 µs** (main + #136), against 483 µs in run 1. The snapshot load is about twice as fast as run 1's, bound by single-threaded zstd decoding and about level with the download.

### Costs of run 2

| Item | Approx. |
|---|---|
| c6id.4xlarge, ~0.3 h | ~$0.25 |
| i4i.8xlarge, ~2.15 h | ~$5.90 |
| Upload, ~1.9 GB | ~$0.17 |

## Run 1 (main 2dda760)

**Code:** private/main 2dda760 (#121 merged). **Image:** Ubuntu 24.04 LTS, x86-64.
**Machines:**
- **Step 1:** c6id.4xlarge. Intel Xeon Platinum 8375C (Ice Lake) at 2.90 GHz, 8 cores and 16 threads, 30 GiB of memory, 1 local NVMe.
- **Step 2:** i4i.8xlarge. The same processor model, 32 threads, 247 GiB of memory, 2 local NVMe as RAID 0 (6.8 TB).

**Client detects:** `sha=true wide=true ifma=true quick=true anyShift=true compiled=true jit=true`, so SHA-NI, AVX-512 F/BW/DQ/VL, IFMA and BMI2 are all in use and the JIT reservation was granted.

### Step 1: offline benchmarks (c6id.4xlarge, network namespace with only lo)

Run with `deploy/ec2/step1-offline.sh` (REPS=5). The raw output (`results.txt`, `bench.jsonl`, `crypto.log`) is kept with the run's records, not in the repository.

#### Crypto, per operation (`deploy/ec2/bench/crypto.lean`; best of 5 rounds, the five runs agree within ±1%)

| Operation | Time | What it is | Notes |
|---|---|---|---|
| ed25519 verify | **483 µs** | one signature | About 10x typical optimized libraries: the first target. |
| PoH chain, 20,000 SHA-256 of 32 bytes | 8,094 µs (**0.405 µs a hash**, 2.47 M hashes/s) | `Entry.iterate` | Under Alpenglow a block has about one hash per entry, so this is not on the critical path. |
| SHA-256 compression ×20,000 | 31,013 µs (1.55 µs each) | `Fast.Ref.sha256Blocks`, the **reference** (portable) path | Not the SHA-NI path. |
| BLAKE3 XOF, 2,048 bytes of a 200-byte account | **3 µs** | the lattice hash's per-account cost | |
| Signature Merkle root of 200 signatures | 294 µs | `Entry.signatureRoot` | |

#### Workloads (`deploy/ec2/bench.py`; 5 runs each, all ok)

| Workload | Median wall | Min–max | Median user CPU | Median sys | Max RSS | What it does |
|---|---|---|---|---|---|---|
| block | **112.8 ms** | 112.6–113.5 | 111.6 ms | 1.0 ms | 12.4 MiB | Verifies a mainnet block on one core: 183 transactions, 203 ed25519 signatures, 180 PoH hashes. It does **not** execute the block. About 98 ms of it (88%) is the 203 signature checks. |
| snapshot_w1 | 39.8 ms | 39.5–39.9 | 33.0 ms | 7.0 ms | 12.4 MiB | Loads and verifies the test snapshot (1.59 MB of data) into 1 shard |
| snapshot_w4 | 33.9 ms | 33.8–34.7 | 34.7 ms | 7.2 ms | 12.4 MiB | The same, 4 workers and shards |
| snapshot_w16 | 34.0 ms | 33.5–35.1 | 38.1 ms | 11.5 ms | 12.4 MiB | The same, 16 workers and shards: no gain past 4 at this size |
| account_lookup_x10 | 2.5 ms | 2.4–3.0 | 2.1 ms | 0.3 ms | 12.4 MiB | 10 account lookups in the store |
| tx_example | 2.8 ms | 2.8–2.9 | 2.1 ms | 0.7 ms | 12.6 MiB | One transfer transaction executed |
| amm_example | 71.7 ms | 71.4–73.4 | 57.0 ms | 37.2 ms | 12.6 MiB | The AMM example program executed |

#### Suite timings

| Step | Wall time |
|---|---|
| `make test` (107 tests) | 37 s |
| `make proofs` (97 theorems) | 38 s |
| `make lean-gaps` | 61 s |
| `setup.sh` in full (packages, NVMe, elan, Lean 4.36.0 download, `make`) | about 10 min |

### Step 2: mainnet, receive-only (i4i.8xlarge)

#### Gossip (node with `--duration 600`, before shreds)

| Measure | Value |
|---|---|
| Nodes seen | 4,037 after 10 s, 5,697 after 10 min |
| Signatures verified | 4,354,542 in 10 min (bad: 0) |
| Signature rate | ~4,500/s at start, ~7,000/s at 10 min |
| CPU | the node's 4 busy processes at ~95% each, about 4 cores |
| Receive rate | 1.3–2.8 MB/s |

#### Snapshot load (`leansol snapshot --url ... --workers 16`)

| Measure | Value |
|---|---|
| Snapshot | slot 477,364,354, epoch 1105, 125.1 GiB compressed, 330.7 GiB account data |
| Read rate | 36.6 MiB/s at start, 42.2 MiB/s at 15% (compressed bytes) |
| Unpack rate | about 77 GiB unpacked in the first ~8 min |
| Accounts | 194 M accounts from 39,867 files at 15% |
| CPU | the parent at ~93% of one core (the bottleneck); the 16 workers at ~12% each |
| Network | 48 MiB/s received in total (gossip included) |
| Disk | 33 GB used at 15% (88 bytes per account plus data with the zeros squeezed out) |
| Total time | **2,991 s (49.9 min)** to load and verify: 1,237,300,757 accounts, lattice hash = the manifest's, lamports = supply, 355.1 GB of data |
| Read rate, whole load | 42.8 MiB/s compressed (125.1 GiB), 492.7 GiB unpacked |
| Store on disk | 206.1 GiB in 16 shards |

#### Follow: node and executor (`step2-follow.sh run`, receive-only)

A block fetcher that never returned stopped the executor every time (see "Known limits" below), so these numbers come from the stretches when it ran.

| Measure | Value |
|---|---|
| Mainnet slot rate | **4.66 slots/s (~215 ms a slot)**: 5,877 slots in 21 min (13:28–13:49 UTC) |
| Executor, ms a block (`--workers 8`) | 85–250 ms when the block is on hand (as reported per interval); single blocks up to 151 s while waiting on a fetch that never returned |
| Executor throughput, no stall | **4.3 blocks/s** (1,577 blocks in 366 s, 96 fetchers), against the chain's 4.66, so the lag grew slowly |
| Catch-up | none: the lag grew from 20,433 to 26,353 slots over ~45 min; the tip was never reached |
| Back-fill fetch rate | 0.6–1.5 blocks/s with 24 fetchers; ~4–5 blocks/s with 96 (first minute) |
| Fetchers that never returned | 1 of 24 within ~5 min; 7 of 96 within 22 min; slot 477367380 hangs one every time |
| Bank hashes | **~3,000 blocks (slots 477,364,355–477,367,378), every one matching mainnet's; 0 differed** |
| Blocks before final | 73 of 2,090 executed early (run 3); 81 finality certificates checked |
| Node: shreds | ~1.48 M shreds in ~7 min (~3,500/s), 0 bad; blocks rebuilt and verified ~4.6/s, 0 invalid; kernel drops 0 |
| Node: gossip | 4,400–5,800 nodes; 5,000–7,900 signatures/s verified, 0 bad |
| CPU, node | 4 processes at ~86–95% each (about 4 cores) |
| CPU, executor | main 30–45% of a core; 8 workers 13–17% each; fetchers ~0% except hung ones (20–47% each, spinning) |
| Memory, executor | main 6.2 GB of its own (anonymous; held accounts, capped at ~400 k accounts or 5 GB) + ~33 GB of the mapped store; workers ~2.1 GB of their own each |
| Memory, node | ~46 MB main + ~110–310 MB per child |
| Save (`checkpoint`) | 393,926 held accounts, 401 MB log, 944 ms |
| TERM stop and resume | saved at the last final block in ~1 s; `--live` resumed with the status cache (151 blocks) and the same bank hash, 4 times |
| Upload | ~8 GB/hour (3,127 MB in 23 min), mostly repairs served |
| Disk growth | store 206 GiB + spool and log: 239 GB used at the end of the snapshot load; ~4% of 6.8 TB throughout |

#### Costs of run 1

| Item | Approx. |
|---|---|
| c6id.4xlarge, ~0.5 h | ~$0.40 |
| i4i.8xlarge, ~1.9 h | ~$5.20 |
| Upload, ~4 GB | ~$0.35 |

### Known limits seen in run 1 (since addressed: incremental snapshots #129–#133, the fetch deadline #127, the fetch dispatch #141/#142, ed25519 #135/#136, the snapshot unpacker #131/#134)

These are what the numbers above were measured with, so they are what an optimization is measured against:

- **The node does not reach the tip from a snapshot.** It fetches the blocks it missed from validators one at a time over repair, slower than mainnet makes them. It has no incremental snapshots, so it starts ~20,000 slots behind. And a fetch can go on forever while datagrams keep arriving, which starves every Nth slot.
- **Execution is about as fast as the chain, not faster:** 4.3 blocks/s against 4.66 slots/s, and limited by waiting rather than by CPU.
- **ed25519 verification** is the largest single CPU cost: about 88% of a block's verification, and about 3–4 cores of the node's gossip.
- **The snapshot load** is bound by one core.

## How to re-measure

- **Step 1:** on a c6id.4xlarge (or any Ice Lake x86-64 with AVX-512), `deploy/ec2/setup.sh` then `deploy/ec2/step1-offline.sh` (REPS=5). Compare the medians in `results.txt`.
- **Step 2:** on an i4i.8xlarge, `deploy/ec2/step2-follow.sh snapshot`, then `run`. Read `replay.log` (`ms a block`, `slots behind`) and `watch.log` every 60 s. Since run 2, `replay.log` also has `phases` and `fetch` lines, and `watch.log` has machine samples. `step2-follow.sh profile 60` records perf on the executor. To name its addresses, `deploy/ec2/name-profile.sh` (which `profile` runs) rebuilds the binary with `build/leanc ... -m` to get its map, checks it is byte-identical to the one profiled, and prints each function's share; with `CALLERS="Bls12381.fmul Rt.alloc"` it also prints who calls those functions, from the call graphs. (It sorts the map first: the map was not in address order before #247, and a lookup that took it as sorted named Bls12381.fmul "Aes.encrypt" in run 4's profiles; since #247 the drop routines have lines of their own, `(drop TYPE)`, where run 4 showed "(constant".) Step 2 connects to mainnet, receive-only; see `deploy/ec2/step2.md`.
