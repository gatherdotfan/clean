# Step 2: follow mainnet without voting

> **NOT TO BE RUN YET.** This step connects to mainnet. It waits until the project owner lifts the
> no-live-network rule. [`step2-follow.sh`](step2-follow.sh) refuses to start without
> `LIVE_OK=the-user-lifted-the-no-live-network-rule`.

The node joins gossip, receives every block as shreds, verifies each one and saves it. The executor
then runs each block against a mainnet snapshot and compares its bank hash with the one the block's
footer states, which is Agave's. This step answers one question: does the client compute the same
state as the validators, block after block, on real hardware? The node holds no stake, never votes,
never leads a block and takes no transactions.

## Before

- [ ] Step 1 passed on this instance (`results.txt` ends with `steps failed: 0`), and `sha=true wide=true jit=true`.
- [ ] The no-live-network rule has been lifted in writing, for this run.
- [ ] Security group, inbound: UDP 8001 from anywhere (gossip, shreds and repair share the port;
      validators ping it before they send anything). SSH from your address only. Nothing else.
      Nothing listens on TCP: metrics are on 127.0.0.1:9184 (use `ssh -L 9184:127.0.0.1:9184` to see them).
- [ ] Outbound: open. The node reaches the entrypoints and validators over UDP. The snapshot comes over
      HTTP from a validator's RPC port, and the executor fetches the blocks it is missing from validators.
- [ ] A billing alarm on the account, and the instance's stop time decided in advance.
- [ ] `df -h /var/lib/leansol`: at least 400 GB free. The store is about 210 GB, and the spool and the
      executor's change log grow from there.

## Run

```sh
export LIVE_OK=the-user-lifted-the-no-live-network-rule
deploy/ec2/step2-follow.sh snapshot   # about 1.5 h: finds the newest snapshot a validator serves and loads it
tmux new -s follow                    # so a dropped SSH does not stop it
deploy/ec2/step2-follow.sh run        # node, executor, and a sample line every minute
```

`FETCHERS=96 deploy/ec2/step2-follow.sh run` sets how many processes fetch the blocks the node missed
(`--fetchers`; unset, the executor's default of 24). Those fetches bound how fast the executor can catch
up: on 2026-12-04, 24 fetchers back-filled 0.6–1.5 blocks a second, below mainnet's 4.66 slots a second,
and 96 kept it above that.

What it starts, as [`deploy/leansol.service`](../leansol.service) and
[`deploy/leansol-replay.service`](../leansol-replay.service) do:

```
leansol --plain --identity /var/lib/leansol/identity.key --port 8001 --tvu-port 8001 \
        --state /var/lib/leansol/state --spool /var/lib/leansol/spool --metrics 127.0.0.1:9184
leansol replay --state /var/lib/leansol/state --blocks /var/lib/leansol/spool --live \
        --node 127.0.0.1:9184 --workers 8
```

These are left out on purpose: `--identity` on the executor (with it, the executor would make blocks
in that identity's leader slots), `--votes`, `leansol vote`, `--tpu-port` and `--transactions`.

Logs: `/var/lib/leansol/step2/{node,replay,watch}.log`.

## What to watch

| what | where | good |
|---|---|---|
| Bank hashes | `replay.log`: `slot N: K blocks executed, every bank hash matching ...` | the line keeps coming. That is the comparison with Agave: each block's footer states the bank hash Agave's validators computed, and a final block whose hash differs stops the executor. |
| A leader's bad block | `replay.log`: `its bank hash is not the one its footer states, so it is not built on` | rare, and not a stop. If the chain later makes that block final, the executor stops: then the client is wrong. |
| Replay lag | `... N slots behind` in `replay.log`, and in `watch.log` | falls, if the executor is faster than the chain. From a snapshot it starts tens of thousands of slots behind, because the snapshot is hours old. Do not assume 400 ms a slot: on 2026-12-04 mainnet made 4.66 slots a second (about 215 ms a slot), and on an i4i.8xlarge with `--workers 8` and 96 fetchers the executor took 85–250 ms a block when the block was on hand, 4.3 blocks a second at best. That is slower than the chain, so the lag grew (from 20,433 to 26,353 slots in about 45 min) and the tip was never reached. To catch up the executor needs well under 215 ms a block on average, waits for fetches included. If the lag rises steadily, the executor is too slow on this machine: record `ms a block` and stop. |
| Blocks received | `leansol_blocks_verified_total`, `leansol_blocks_invalid_total`, `leansol_slots_repaired_total` | verified rises about 2.5 a second. Invalid stays near 0. |
| Signatures | `leansol_signatures_bad_total` | stays near 0. |
| CPU | `top`, `mpstat -P ALL 60` | the node takes about 6 cores, the executor 1 plus its workers. |
| Memory | `free -g` in `watch.log` | stays steady. A steady climb over hours is a leak to report. |
| Disk | `df` in `watch.log` | the spool is trimmed as the state is saved, so it settles. |
| Egress | `watch.log` (from `/proc/net/dev`), and `leansol_tx_bytes_total` | see below. |

## Expected egress

Inbound is the large figure: about 36 Mbit/s of shreds, plus the snapshot (127 GiB, once) and the
missing blocks the executor fetches while it catches up.

Outbound is these three things:

- gossip pushes, pulls and pings: small;
- repair answers: capped by the node at 12 MB a second, and on mainnet about a thousand requests in the first minute;
- retransmitted shreds: probably none. Shreds go on only from the first 201 places in each turbine tree, and unstaked nodes come after the roughly 650 staked ones.

My estimate is a few Mbit/s on average, which is tens of GB a day. That is an estimate, not a
measurement, and the first hour's `watch.log` gives the real figure. `EGRESS_CAP_GB` (50 by default)
stops the run if the estimate is wrong. At AWS's internet egress price (about $0.09 a GB), 50 GB is
about $4.50.

## Stop conditions

`step2-follow.sh` stops both processes itself when any of these holds:

1. **A final block's bank hash differs** from the one computed here. This is the finding the test
   exists for. Keep the instance and everything in `/var/lib/leansol`. Then run
   `leansol replay --state /var/lib/leansol/state --blocks /var/lib/leansol/spool --resume --lines`
   and compare its lines with a public RPC's record of that block.
2. The executor or the node exits on its own: the tail of its log says why.
3. Egress passes `EGRESS_CAP_GB`.
4. The disk passes `DISK_MAX_PCT` (90%).
5. `MAX_HOURS` pass (12 by default).

Stop it by hand too if any of these happens:

- the lag rises for an hour;
- invalid blocks or bad signatures climb;
- memory climbs steadily;
- AWS sends an abuse or billing notice.

## Stop

```sh
deploy/ec2/step2-follow.sh stop      # ends the watcher, then SIGTERM to both. The executor saves its state as it stops.
```

One watcher at a time: `run` and `watch` refuse to start while another watcher is alive
(its pid is in `/var/lib/leansol/step2/watch.pid`). `stop` ends the watcher at once, without waiting
out the sample interval; the watcher stops the node and executor it found running when it started,
never those of a later `run`, and `stop` then ends anything still running.

Then copy off `/var/lib/leansol/step2/` and the step 1 results, and stop or terminate the instance.
Instance store is erased on stop, including the 210 GB state, and the next run loads a snapshot again.
