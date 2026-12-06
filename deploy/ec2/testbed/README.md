# Epoch cells: run 4's turn and payout on the offline test bed

`epoch-cells.py` replays epoch 1107's turn (slot 478,224,000, where run 4's executor took 80,690 ms in
`new bank`) and the payout after it, once per cell of `epoch-cells.tsv`, from the run 4 inputs testbed.py
uses (`state-pre/`, `step2/blocks/`; `state-final/` if staged). It needs #278 (`deploy/ec2/testbed.py`,
`testbed_replay.py`, `replay-cpu.py`). testbed.py itself is not changed: the cells run through its `measure()`
(the same replay under per-process accounting, the same `results.tsv` row) and its loopback-only namespace.

    deploy/ec2/testbed/epoch-cells.py --dry-run                        # the plan, from the binary's --help
    deploy/ec2/testbed/epoch-cells.py --input /data/run4 --out /data/epoch-1107

Run it unattended (`nohup ... > epoch.log 2>&1 &`); its last line is `EPOCH-CELLS-END`. It runs with no
network: outside a loopback-only namespace it re-runs itself in one (`sudo unshare --net`, as testbed.py).

## What it does

1. **Checkpoint (once).** state-pre was saved about 17,500 slots before the boundary. A reflink copy of it is
   taken past them by `replay --live --until BOUNDARY-32 --fetchers 0 --node 127.0.0.1:9 --workers 7` over hard
   links to the saved blocks (`--live` deletes the blocks its saves pass), and the state it saves
   (`checkpoint/live/bank.bin`) must lie in [BOUNDARY-32, BOUNDARY). Should it fail, run out of time
   (`--prep-timeout`, 3 h) or execute no block for `--prep-stall` (900 s), it is stopped (SIGTERM) and the
   cells start from state-pre instead (`--resume`), each replaying the ~17,500 slots before the boundary too and
   allowed `--fallback-factor` (4) times `--timeout`: slower, the same data. `--checkpoint DIR` reuses one;
   `--no-checkpoint` starts every cell from state-pre.
2. **Cells.** Each replay cell is `replay --resume --count N --timing` with its options, on a fresh reflink copy
   of the checkpoint, the page cache dropped first (cold: the turn reads ~1.35 million stake accounts from
   the store). N covers the blocks before the boundary and `--after` (1000) blocks from it: the payout of
   ~1.35 million accounts at 2,048 a block is about 660. Rounds interleave (control, rw8, rw16, control, ...).
   Each turn cell runs the turn alone (`deploy/ec2/bench/epoch_turn.lean`, built from the tree) on state-pre,
   the process first holding BALLAST_MB of memory written to.
3. **Per cell**, beside testbed.py's `results.tsv` row, a row of `epoch.tsv`:
   - the turn: `turn_ms` (`stake rewards worked out in`), `turn_new_bank_ms` (the boundary block's `new bank`),
     `turn_timing` (with `--reward-workers`: where the time went), `started_ms` (the fork cost);
   - the payout, per payout block: `pay_ms`, `new_bank`, `lattice`, `hashed_end` (p50, p90, max), and with
     `--lattice-deltas` the blocks whose changes went to the workers (`sent_blocks`) and the changes still
     counted here (`counted_here`);
   - memory: VmHWM of the measured process (`main_vmhwm_kib`), the largest of the others (workers, reward
     workers, readers), their sum, and the number of processes;
   - `leftover`: processes of the binary still there once the measured process has exited (after 60 s), which
     are listed in the cell's `leftover.txt` and killed; the cell then fails;
   - identity: `rewards_sha256` (STATE/replay/rewards.bin; it must equal state-final's when staged, and every
     cell's), `stakes_sha256` (the next epoch's stakes), `final_hash`; the slots executed and the last bank hash
     must be the first cell's; every block must MATCH. A turn cell's `turn.bin` must be the same in all of them.
   A cell fails (and the run goes on) on a mismatch, an incomplete payout, a timeout (`--timeout`, 5400 s),
   a check that stops the replay (`--lattice-deltas-check`) or a leftover process.

## The cells (epoch-cells.tsv)

| cell | options | measures |
|---|---|---|
| control (2 rounds) | `--workers 7` | the turn in replay's own process; P1's payout (main) |
| rw8, rw16 (2 rounds) | `--reward-workers 8` / `16` | G1 (#285): the turn in K processes, cold |
| deltas | `--lattice-deltas` | F1 (#273) + P2 (#290): payout blocks' lattice by the workers' deltas |
| deltas-check | `--lattice-deltas --lattice-deltas-check` | every block's lattice also worked out here and compared |
| fork-0, fork-3584, fork-13312 | bench, 16 processes | fork cost at 0, 3.5 GB (mainnet's node), 13 GB (run 4's executor) resident |
| turn-3584 | bench, one process | the reference for the fork cells |
| memory-off, memory-deltas | `--workers 7`, and `--lattice-deltas` | memory over the whole run 4 range (below) |

A cell whose option the binary does not list (`replay --help`) is skipped and said so: build the combination
the bed is for (main, which has #285 since 88a61af, with #273 and #290).

What to read: rw8/rw16 against control (`turn_ms`, `turn_new_bank_ms`, `started_ms`, VmHWM); deltas against
control (payout `lattice`, `hashed_end`, `new_bank`; `counted_here` 0); deltas-check passing; fork-*
`started_ms` against ballast; `leftover` 0 everywhere. VmHWM includes the account cache: on the scale store
the measured process peaked at 6.8 GB in control and 1.3 GB with `--lattice-deltas`, its cache holding the
same 1,201,177 accounts in 2,869 MB and 525 MB.

## Memory cells

memory-off and memory-deltas replay every saved block of run 4 from state-pre (about 88,000 blocks, the boundary
and its payout among them) with `--timing` and `--workers 7`, the second adding `--lattice-deltas`; they
decide whether deltas also cures run 4's growth of main by ~1.8 GB/h (main kept each account's 2 KB lattice
contribution in its account cache). For a fair comparison both start alike: from a fresh copy of state-pre,
with the page cache dropped (cold), the account cache at its default, one after the other, after every other
cell. Every 30 s (`--sample-every`) a row of the cell's `memory-NAME.tsv`: seconds, slot, blocks executed,
main's RSS and VmHWM, the sum over every process of the binary of RSS (a page shared after a fork counted in
each) and of PSS (counted once), the number of processes, and the account cache's accounts and MB (from the last
`timing:` line that says it). Their `epoch.tsv` rows add: blocks executed, last slot, RSS and PSS at the end,
main's growth per hour and per 1,000 blocks and the PSS sum's per 1,000 blocks (least squares over the samples
after the first fifth), the cache at the end, VmHWM of every process (replay-cpu.py). Per 1,000 blocks is the
figure to set beside run 4 (which executed ~18,600 blocks an hour at the tip, so 1.8 GB/h is ~97 MB per 1,000).
The identity gates: every block MATCHes, the run reaches the end of the saved blocks, and both cells execute the
same slots to the same last bank hash. Each may take `--memory-timeout` (8 h).

## Duration

About 1.5–2 h for the epoch cells (prep 30–60 min; 8 replay cells of ~5 min; 4 turn cells of ~2 min), then
about 2.5 h for each memory cell (run 4 caught up at ~10 blocks/s after its restart; ~88,000 blocks), so about
7 h in all; the memory cells' logs are a few hundred MB each. `--only` runs a subset.

## Dry run

On the dev box, against the bench's scale store (1,347,631 stake accounts, 659 payout blocks, boundary at slot
480; its footers' certificates are not really signed, so `--live` makes no block final there and the prep fell
back, as it would on the bed), with main + #285 + #273 + #290 built together (and #278's files):

    epoch-cells.py --input IN --out OUT --boundary 480 --before 16 --after 700 --base '--signatures 0' \
      --allow-slow-copy --prep-stall 60 --only control,rw8,rw16,deltas,deltas-check,fork-0,fork-3584,turn-3584

All 11 cells passed (708 blocks, 708 MATCH each, the same slots and last bank hash, the same rewards.bin and
next stakes in every replay cell, the same turn.bin in every turn cell, the page cache dropped, nothing left
over). Medians, ms: the turn 3,317 / 3,741 (control), 1,126 / 1,278 (rw8), 1,030 / 1,219 (rw16), started in
6-8 ms; payout blocks' lattice hash 14-17 (control), 4 (deltas, all 659 blocks sent, 0 counted here), 24
(deltas-check); hashed at the end 4,850 accounts (control) and 621 (deltas); the bench's fork cost 5 ms
from 0.4 GB and 55 ms from 4 GB resident.

The memory cells, on the same store (`--only memory-off,memory-deltas --sample-every 5`): both ok, 708 blocks
to slot 1152, every block MATCH, the same slots and last bank hash, nothing left over. Main's RSS at the last
sample: 6,148,144 KiB (off) and 1,317,088 KiB (deltas); the cache 2,869 MB and 525 MB; growth over the payout
8,980 and 896 MB per 1,000 blocks (on a store whose every block is a payout block of 2,048 accounts: only the
ratio means anything here).
