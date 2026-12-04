# Performance baseline: EC2 run of 2026-12-04

The numbers to compare any optimization against. Re-measure on the same instance type with the same
command, and compare medians.

**Code:** private/main 2dda760 (#121 merged). **Image:** Ubuntu 24.04 LTS, x86-64.

**Machines:**
- **Step 1:** c6id.4xlarge. Intel Xeon Platinum 8375C (Ice Lake) at 2.90 GHz, 8 cores and 16 threads, 30 GiB of memory, 1 local NVMe.
- **Step 2:** i4i.8xlarge. The same processor model, 32 threads, 247 GiB of memory, 2 local NVMe as RAID 0 (6.8 TB).

**Client detects:** `sha=true wide=true ifma=true quick=true anyShift=true compiled=true jit=true`, so SHA-NI, AVX-512 F/BW/DQ/VL, IFMA and BMI2 are all in use and the JIT reservation was granted.

## Step 1: offline benchmarks (c6id.4xlarge, network namespace with only lo)

Run with `deploy/ec2/step1-offline.sh` (REPS=5). The raw output (`results.txt`, `bench.jsonl`, `crypto.log`) is kept with the run's records, not in the repository.

### Crypto, per operation (`deploy/ec2/bench/crypto.lean`; best of 5 rounds, the five runs agree within ±1%)

| Operation | Time | What it is | Notes |
|---|---|---|---|
| ed25519 verify | **483 µs** | one signature | About 10x typical optimized libraries: the first target. |
| PoH chain, 20,000 SHA-256 of 32 bytes | 8,094 µs (**0.405 µs a hash**, 2.47 M hashes/s) | `Entry.iterate` | Under Alpenglow a block has about one hash per entry, so this is not on the critical path. |
| SHA-256 compression ×20,000 | 31,013 µs (1.55 µs each) | `Fast.Ref.sha256Blocks`, the **reference** (portable) path | Not the SHA-NI path. |
| BLAKE3 XOF, 2,048 bytes of a 200-byte account | **3 µs** | the lattice hash's per-account cost | |
| Signature Merkle root of 200 signatures | 294 µs | `Entry.signatureRoot` | |

### Workloads (`deploy/ec2/bench.py`; 5 runs each, all ok)

| Workload | Median wall | Min–max | Median user CPU | Median sys | Max RSS | What it does |
|---|---|---|---|---|---|---|
| block | **112.8 ms** | 112.6–113.5 | 111.6 ms | 1.0 ms | 12.4 MiB | Verifies a mainnet block on one core: 183 transactions, 203 ed25519 signatures, 180 PoH hashes. It does **not** execute the block. About 98 ms of it (88%) is the 203 signature checks. |
| snapshot_w1 | 39.8 ms | 39.5–39.9 | 33.0 ms | 7.0 ms | 12.4 MiB | Loads and verifies the test snapshot (1.59 MB of data) into 1 shard |
| snapshot_w4 | 33.9 ms | 33.8–34.7 | 34.7 ms | 7.2 ms | 12.4 MiB | The same, 4 workers and shards |
| snapshot_w16 | 34.0 ms | 33.5–35.1 | 38.1 ms | 11.5 ms | 12.4 MiB | The same, 16 workers and shards: no gain past 4 at this size |
| account_lookup_x10 | 2.5 ms | 2.4–3.0 | 2.1 ms | 0.3 ms | 12.4 MiB | 10 account lookups in the store |
| tx_example | 2.8 ms | 2.8–2.9 | 2.1 ms | 0.7 ms | 12.6 MiB | One transfer transaction executed |
| amm_example | 71.7 ms | 71.4–73.4 | 57.0 ms | 37.2 ms | 12.6 MiB | The AMM example program executed |

### Suite timings

| Step | Wall time |
|---|---|
| `make test` (107 tests) | 37 s |
| `make proofs` (97 theorems) | 38 s |
| `make lean-gaps` | 61 s |
| `setup.sh` in full (packages, NVMe, elan, Lean 4.36.0 download, `make`) | about 10 min |

## Step 2: mainnet, receive-only (i4i.8xlarge)

### Gossip (node with `--duration 600`, before shreds)

| Measure | Value |
|---|---|
| Nodes seen | 4,037 after 10 s, 5,697 after 10 min |
| Signatures verified | 4,354,542 in 10 min (bad: 0) |
| Signature rate | ~4,500/s at start, ~7,000/s at 10 min |
| CPU | the node's 4 busy processes at ~95% each, about 4 cores |
| Receive rate | 1.3–2.8 MB/s |

### Snapshot load (`leansol snapshot --url ... --workers 16`)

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

### Follow: node and executor (`step2-follow.sh run`, receive-only)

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

### Costs of this run

| Item | Approx. |
|---|---|
| c6id.4xlarge, ~0.5 h | ~$0.40 |
| i4i.8xlarge, ~1.9 h | ~$5.20 |
| Upload, ~4 GB | ~$0.35 |

## Known limits seen in this run

These are what the numbers above were measured with, so they are what an optimization is measured against:

- **The node does not reach the tip from a snapshot.** It fetches the blocks it missed from validators one at a time over repair, slower than mainnet makes them. It has no incremental snapshots, so it starts ~20,000 slots behind. And a fetch can go on forever while datagrams keep arriving, which starves every Nth slot.
- **Execution is about as fast as the chain, not faster:** 4.3 blocks/s against 4.66 slots/s, and limited by waiting rather than by CPU.
- **ed25519 verification** is the largest single CPU cost: about 88% of a block's verification, and about 3–4 cores of the node's gossip.
- **The snapshot load** is bound by one core.

## How to re-measure

- **Step 1:** on a c6id.4xlarge (or any Ice Lake x86-64 with AVX-512), `deploy/ec2/setup.sh` then `deploy/ec2/step1-offline.sh` (REPS=5). Compare the medians in `results.txt`.
- **Step 2:** on an i4i.8xlarge, `deploy/ec2/step2-follow.sh snapshot`, then `run`. Read `replay.log` (`ms a block`, `slots behind`) and `watch.log` every 60 s. Step 2 connects to mainnet, receive-only; see `deploy/ec2/step2.md`.
