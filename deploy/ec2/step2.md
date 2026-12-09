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

`TIMING=0 deploy/ec2/step2-follow.sh run` starts the executor without `--timing`. By default it has it: two
`timing:` lines a block in `replay.log` (about 4–8 MB an hour) on where its time went, one of them saying
whether the block's footer was worked out while its transactions ran and how many of the footer's accounts
were hashed then. They carry no slot number: count them, or read them beside the `phases` lines.

What it starts (`step2-follow.sh run`):

```
leansol --plain --identity /var/lib/leansol/identity.key --port 8001 --metrics 127.0.0.1:9184 \
        --tvu-port 8001 --state /var/lib/leansol/state --spool /var/lib/leansol/spool
leansol replay --state /var/lib/leansol/state --blocks /var/lib/leansol/spool --live \
        --node 127.0.0.1:9184 --workers 8
```

These are the node and the executor of [`deploy/leansol.service`](../leansol.service) and
[`deploy/leansol-replay.service`](../leansol-replay.service), less what only voting needs: the units
also give the node `--vote-port 8004` and the executor `--votes 8005`, for the vote service of
[`deploy/leansol-vote.service`](../leansol-vote.service) (step 3). The units also differ in this: the
node unit runs `--tiles 4 --fanout 3`, and the executor unit has no `--workers` (so none, its default).

These are left out on purpose: `--identity` on the executor (with it, the executor would make blocks
in that identity's leader slots), `--votes`, `--vote-port`, `leansol vote`, `--tpu-port` and `--transactions`.

Logs: `/var/lib/leansol/step2/{node,replay,watch}.log`, and the machine samples below.

## Where the executor's time goes

The question for this run is why the executor takes as long as it does a block: reading accounts from
the store (disk), computing, or waiting for the workers or for blocks. Three sources answer it.

1. **`phases` lines in `replay.log`** (after each `slot N: K blocks executed` line, and in
   `replay.json`): the executor's own split of its time, by what it was doing, each phase with the major
   page faults it had (disk waits of main's own, per phase: the per-process counts in `procs.log` cannot
   tell which phase they fell in), and a `fetch` line on the blocks asked for and found (see "Blocks
   coming in" below). A client from before the per-phase timing prints none.
2. **Machine samples**: each minute the watcher writes, in `/var/lib/leansol/step2`:

   | file | one line per sample | read it as |
   |---|---|---|
   | `disk.log` | per device of the data disk (the RAID and each NVMe in it): reads a second, kB read a second, `r_await_ms` (ms a read takes), writes the same, queue length, `%util` | `iostat -x`, from the same `/proc/diskstats` counters. On `md0` the time columns read 0 (the kernel does not time a RAID's requests); its members' are the real ones. |
   | `vm.log` | major page faults a second, kB paged in, swap in/out, CPU % user, system, iowait, idle, steal | `vmstat`. A major fault is a read from disk of the memory-mapped store; with readahead one fault can bring in many pages, so kB paged in is the volume and faults are the count of waits. |
   | `procs.log` | the executor's main process (`main`), each signature checker (`s0`…), each worker (`w0`…, and `hash`, the one hashing accounts aside), each fetcher (`f0`…): % CPU, major faults a second, `%io_wait` (time waiting on disk, page-fault reads included), `%runq_wait` (time ready but without a CPU); then a line summing each group | `top` and `pidstat`, per process. The roles are those replay writes down as it starts each process (`$STATE/replay/children`); an executor built before it did shows its children as `c0`… instead. `%io_wait` needs `kernel.task_delayacct = 1` (setup.sh sets it); the watcher says so when it is off. |
   | `machine.last` | the latest sample summed up in one line, also in `watch.log` and printed by `status` | |

3. **`deploy/ec2/step2-follow.sh profile [SECONDS]`** (60 by default): `perf` records the executor's
   main process and its busiest worker at once, for that long, and writes the top of the report (by
   binary, then by function) to `profile-TIME.txt`. It attaches to the running processes and stops
   nothing; perf's own cost is a few % of a core while it records. The `perf.data` files stay in
   `step2/perf/` for a deeper look (`perf report -i FILE`); remove them when done. A profile shows
   time on the CPU only: time asleep, waiting on disk or on the workers, is in `procs.log`.

**After about 10 minutes of following, run `profile` first**, then again whenever `ms a block` changes a lot.

How to tell the cases apart:

- **Disk-bound reads**: `main` well under 100% CPU, a high `%io_wait` and major faults a second, and
  `r_await_ms` and `%util` up on the NVMe members. The profile shows kernel page-fault functions
  (`filemap_fault`, `do_page_fault` and the like) high.
- **Computing on main**: `main` near 100% CPU, few major faults; the profile names the functions.
- **Waiting for workers**: `main` low on CPU and on `%io_wait`, workers busy (`w*` high) or answering slowly.
- **Waiting for blocks**: everything low; the `phases` line's sleep and blocks parts high, and the lag
  grows while `ms a block` is low.

## What to watch

| what | where | good |
|---|---|---|
| Bank hashes | `replay.log`: `slot N: K blocks executed, every bank hash matching ...` | the line keeps coming. That is the comparison with Agave: each block's footer states the bank hash Agave's validators computed, and a final block whose hash differs stops the executor. |
| A leader's bad block | `replay.log`: `its bank hash is not the one its footer states, so it is not built on` | rare, and not a stop. If the chain later makes that block final, the executor stops: then the client is wrong. |
| Replay lag | `... N slots behind` in `replay.log`, and in `watch.log` | falls, if the executor is faster than the chain. From a snapshot it starts tens of thousands of slots behind, because the snapshot is hours old. Do not assume 400 ms a slot: on 2026-12-04 mainnet made 4.66 slots a second (about 215 ms a slot), and on an i4i.8xlarge with `--workers 8` and 96 fetchers the executor took 85–250 ms a block when the block was on hand, 4.3 blocks a second at best. That is slower than the chain, so the lag grew (from 20,433 to 26,353 slots in about 45 min) and the tip was never reached. To catch up the executor needs well under 215 ms a block on average, waits for fetches included. If the lag rises steadily, the executor is too slow on this machine: record `ms a block` and stop. |
| Where a block's time goes | `replay.log`: the `phases ...` line after each `blocks executed` line, and `"phases"` in the spool's `replay.json` (microseconds) | record them. Each splits the interval since the last one into phases that add up to it: `sleep`, `blocks` and `ask` are waiting for blocks to arrive; `send`, `wait`, `load`, `run`, `take` and `keep` are the transactions; `checks` is waiting for the signature checkers. |
| Why it goes there | the same `phases` line ends with `major faults N` (each phase that had any, then `the workers' N`); `"faults"` in `replay.json`'s `"phases"` | a major fault is a page of the store read from disk. A phase whose time rises with its faults (`send`, `load`, `keep`, `lattice` above all) is waiting for the NVMe; one whose faults stay near 0 is spending CPU. Many faults on the workers mean they read the store themselves. |
| What the workers wait for | `replay.log`: the `workers ...` line after each `fetch` line (with `--workers`) | record it. At each wait for an answer (`at N waits`), on average and weighed by the time each wait took: the workers with nothing in hand (`empty`), the transactions free to go but not sent (`ready`), and those not sent that wait for others (`blocked`). Then the transactions sent to a worker with others in hand (`sent behind others`) and those sent to an empty one, with the microseconds from their sending to the worker starting them (added up, and the most of one). Then for each worker (`w0`, ...): its answers, the microseconds it worked after sending an answer before it looked for the next message (added up/the most once), and of its transactions that were there before it sent the answer before theirs, how many and the microseconds from that answer to it starting them. The time between blocks, with no transaction on a worker, is the interval less `send`, `wait`, `load`, `run`, `take` and `keep` in the `phases` line. |
| Blocks coming in | `replay.log`: the `fetch ...` line after each `phases` line; `"fetch"` in `replay.json` | `asked`/`again`: slots asked of the fetchers, first time and again (again means a fetcher could not get it, and after a wait of 1 s, doubling up to 30 s, or at once for the slot the chain needs next, another was asked; or one had it for 30 s without a word); `came as asked` with the median and longest ms from asked to found; `unasked`: the node's own; `fetchers waited on B of F`: fetchers with a slot in hand, at most two each (all F waited on and a growing `oldest` mean the fetchers are the limit); `held`/`not executed yet`: blocks on disk ahead of the executor (many not executed means the executor is the limit). While no block goes final these lines still come every 5 s, after a `... none now` line, so a stall shows in them. |
| Blocks received | `leansol_blocks_verified_total`, `leansol_blocks_invalid_total`, `leansol_slots_repaired_total` | verified rises about 2.5 a second. Invalid stays near 0. |
| Signatures | `leansol_signatures_bad_total` | stays near 0. |
| CPU | `top`, `mpstat -P ALL 60`, `procs.log` | the node takes about 6 cores, the executor 1 plus its workers. |
| Disk reads | `disk.log`, `machine.last` | see "Where the executor's time goes". |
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
3. Egress passes `EGRESS_CAP_GB`, or cannot be read for 3 samples in a row. It is counted on the default
   route's interface; if the route moves to another interface, counting goes on from that one's reading.
4. The disk passes `DISK_MAX_PCT` (90%), or its use cannot be read (`df`) for 3 samples in a row.
5. `MAX_HOURS` pass (12 by default), by the clock since boot, which a correction of the wall clock does not move.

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

## A profile at a given slot, a copy of the state, the upload

```sh
setsid deploy/ec2/step2-follow.sh profile-at 478223950 300 &   # 300 s of profile once the executor passes the slot
deploy/ec2/step2-follow.sh stop; deploy/ec2/step2-follow.sh copy-state pre; setsid deploy/ec2/step2-follow.sh run &
deploy/ec2/step2-follow.sh upload s3://BUCKET/run4             # after the last `stop`
```

`profile-at` waits on the executor's `N blocks executed` lines (the final slot) and ends by itself, profiled
or not, once the slot is passed or the executor stops. `copy-state` refuses while anything runs (the executor
saves its state as it stops), and writes `$DATA/state-NAME.part` first, renamed when whole: on the i4i's ext4
RAID there is no reflink, so 210 GB takes minutes. `upload` also refuses while anything runs, since what it
sends leaves by the network interface and would count against `EGRESS_CAP_GB`; it sends `$DATA/step2` (logs,
samples, profiles, the blocks kept), and each `$DATA/state-*` copy (`copy-state` refuses the name `final`, and
`upload` refuses to start while a `$DATA/state-final` is there). Under `state-final/` it stores
`live/` (the saved bank, stakes and rewards), `replay/` (including the program cache), and `state.json`.
It needs the AWS CLI (`sudo snap install aws-cli --classic`)
and an instance role allowed to put objects in the bucket. It reports the bytes successfully uploaded,
including on a partial failure. A rerun copies the files again.
