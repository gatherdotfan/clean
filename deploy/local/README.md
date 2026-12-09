# A private cluster on loopback

Before the client meets mainnet (`deploy/ec2`), it can meet Agave here: one Agave validator and this
client's node, executor and vote service, in a Linux network namespace that has only `lo`. Nothing here
can reach another machine. `cluster.sh netns` checks that the namespace has no link besides `lo`, no
route, and cannot connect to a public address. Every command that runs in the namespace checks it again
first.

## What it is like

To this client the cluster looks like mainnet:
- Alpenglow from slot 0;
- every feature Agave knows on, except those `lib/Solana/Features.lean` lists as not on mainnet;
- 200 ms slots (64 ticks of 3.125 ms);
- epochs of 432,000 slots;
- a fee of 5,000 lamports a signature.

There are two validators:
- Agave's, with 9/10 of the stake;
- this client's, with 1/10 and its BLS key in its vote account.

The cluster finalizes with Agave alone. This client's votes, certificates and leader windows are real.

## Running it

It runs on Linux (the leanclient VM). You need sudo, for `ip netns`, and Agave built from source. Raise
the kernel's cap on UDP buffers as Agave asks (`sudo sysctl -w net.core.rmem_max=134217728`), or a busy
machine loses shreds to the kernel; the node says so when it starts, and counts them (`kerneldropped=`):

```
git clone --depth 1 --branch v4.3.2 https://github.com/anza-xyz/agave agave-4.3.2
AGAVE_SRC=$PWD/agave-4.3.2 TARGET=$PWD/agave-target deploy/local/build-agave.sh   # ~25 min
make                                                                              # build/leansol
export AGAVE=$PWD/agave-target/release AGAVE_SRC=$PWD/agave-4.3.2
export SPOOL=/somewhere    # where the node saves blocks; SPOOL_MIN_FREE (GB, default 2) is kept free

deploy/local/cluster.sh netns
deploy/local/cluster.sh genesis
deploy/local/cluster.sh agave        # wait ~30 s for the first snapshot (every 100 slots)
deploy/local/cluster.sh node
deploy/local/cluster.sh snapshot
deploy/local/cluster.sh node         # again: restarts the node with the store, for the leader schedule
deploy/local/cluster.sh replay
deploy/local/cluster.sh vote
deploy/local/cluster.sh transfer
deploy/local/cluster.sh status
deploy/local/cluster.sh stop
```

### Where a slot's time goes

Started with `NODE_ARGS=--trace-blocks REPLAY_ARGS=--timing VOTE_ARGS=--timing`, the node says when each
block was whole, verified and saved, the executor when it found each block, executed it and told the vote
service (and, leading, when each piece of its block was cut into shreds and sent, and where the slot's time
went), and the vote service when each vote was decided, recorded, signed and sent, all in the same monotonic
microseconds. `deploy/local/latency.py $DATA/run` puts them together: the vote path from a block's last shred
to the vote sent, stage by stage, with Agave's own on this client's blocks; the leader path of each slot led;
and Agave's leader slots, from its log. `cluster.sh load` (`leansol load`) sends transfers at `RATE` a second
for `LOAD_SECONDS` to the node's TPU over QUIC and to Agave's RPC (`LOAD_ARGS=--rpc-send 0`: the TPU only),
from payers it funds from the faucet; it talks to 127.x.x.x only.

To restart only the node, send SIGTERM to its process group (`run/node.pid`). The `stop` command does
the same for every process it started. Logs go to `$DATA/run/`. Agave's own log, with a `bank frozen`
line for each slot, is `$DATA/run/agave-validator.log`.

## What a run showed (2026-12-03, aarch64 VM, x86-64 client under qemu)

**Gossip.** The node joined through the entrypoint. Agave pinged it and believed it. The node also
completed QUIC handshakes with Agave's Alpenglow vote port, and Agave turned it away with NOT_ADMITTED
while the node had no stake.

**Snapshots.** Loaded from Agave's RPC. The lattice hash over every account equalled both the manifest's
and the snapshot's name.

**Blocks.**
- Received over turbine and checked against the leader schedule: 1,607 blocks, none bad, none by the
  wrong leader. Sets were rebuilt from coding shreds.
- On a heavily loaded VM, about a third of blocks arrived incomplete. All 73 that were fetched over
  repair (`leansol block`) verified. The node had lost none of their shreds itself (no shred dropped
  between its tiles); the kernel had, 241,695 datagrams, for lack of room: `net.core.rmem_max` was
  208 KB, and the node, asking for 32 MB, got that without a word. It now says so, and counts them.

**Execution.**
- Live replay: 298 blocks in a row, every bank hash matching Agave's, with 26 finalization
  certificates checked.
- Offline, slots 1067 to 1280: 198 blocks, all matching, including 15 that carry transfers (fee 5,000).

**Votes.**
- 2,557 votes cast and 1,814 heard.
- 908 certificates made here and 915 received. None failed to hold, and the guard refused none.
- In every slot this node voted on, the block it voted for became final.
- Under qemu the executor ran 2–5 s a block, so it fell behind the chain, and its votes came late.

**Not covered.**
- Leading, and the TPU passing transactions into blocks this node makes: the executor has to be at the
  tip to lead, and under emulation it was not.
- Anything at mainnet's scale.
