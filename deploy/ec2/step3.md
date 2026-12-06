# Step 3: vote, on testnet only

> **NOT TO BE RUN YET.** This step sends votes to a live network. It waits until the project owner
> lifts the no-live-network rule, and until step 2 has run clean on mainnet for hours: every bank hash
> matching, the lag caught up, and memory and disk steady.
>
> **Testnet only. Never mainnet stake, never a mainnet identity or vote account.** A vote on mainnet
> moves real stake's rewards, and a contradictory vote is slashable once slashing is on. Nothing in
> this repository is to be used to vote with mainnet stake.

## What it needs

- **A testnet identity.** Use a new key, made for this test and never used anywhere else. The file is
  a 32-byte seed. The node creates it, mode 600, the first time it is given `--identity FILE`, and
  prints its address (`identity <base58>`) when it starts. Keep the file out of the repository and
  owned by the test user. The BLS key
  the node votes with is derived from this identity
  ([`Alpenglow.blsSecret`](../../lib/Solana/Alpenglow.lean)), so there is no second key file. Whoever
  holds the identity can vote as this validator.
- **A testnet vote account and stake.** This client has no wallet or CLI for these. Use the Solana CLI
  on a separate machine, pointed at testnet (`solana config set --url https://api.testnet.solana.com`).
  - Create the vote account, giving it this identity, a separate authorized withdrawer that stays off
    the instance, and the BLS key and its proof of possession if testnet's Alpenglow vote program asks
    for them. `tests/bls.lean` shows the derivation matches the validators' library. The Solana CLI
    takes a keypair as JSON, a list of 64 numbers: the 32-byte seed, then the public key. Converting
    the identity file to that format is a one-off step, done on the instance, and must leave no copy
    behind.
  - Get testnet stake delegated to it. Testnet SOL has no value, but stake is admitted only at an
    epoch's start, so allow one or two epochs (a day each).
- **A testnet snapshot and executor.** Do step 2 again with `--cluster testnet` (on the node and for
  `snapshot --find`), in a separate state directory, e.g. `/var/lib/leansol/testnet/{state,spool}`.
- **Ports.** Inbound UDP for gossip, shreds and repair (8001), and for votes (8004, QUIC). The node
  tells gossip about the vote port with `--vote-port 8004`.

## Order

1. **Shadow first.** Run `leansol vote --shadow --identity ... --vote-account ... --state ...` next to
   the executor, which is started with `--votes 8005`. It decides and records everything but sends
   nothing. Compare what it would vote with what became final, as the README's 1,700-block run did.
   The supplied systemd unit also starts in shadow mode. [Service unit](../leansol-vote.service)
2. **Then vote.** Once the testnet vote account has active stake, remove `--shadow` from the command.
   For systemd, remove it from `ExecStart`, reload the unit, and restart the service.
   Watch for votes that land in blocks, the
   vote account's credits (`solana vote-account ADDR --url testnet`), and no NOT_ADMITTED once the
   stake is active.

## Rules for the keys and the record

- **Never two instances with one identity.** Two voters with one key will contradict each other, and
  on Alpenglow that is the offence the guard exists to prevent. Stop the old instance and wait until
  its process is gone before you start a new one.
- **The vote record goes with the identity.** `STATE/vote-record.bin` is written to disk, with fsync,
  before each vote is sent. After a restart it is what keeps the node from voting otherwise in a slot
  it voted in. If you move the identity to a new instance, move `vote-record.bin` with it. Instance
  store is erased on stop, so copy the record off before stopping. If it is lost, wait until the chain
  is past every slot the old record could hold before you vote again: the service sends nothing in
  slots before its record's root.
- The identity never goes into the repository, a log, a command line or a support ticket. The
  withdrawer key never goes on the instance.

## Stop

Use ctrl-c, or `systemctl stop leansol-vote`, then stop the executor and the node as in step 2. Copy
off `vote-record.bin` before the instance stops.
