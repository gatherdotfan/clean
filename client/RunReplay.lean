import Sys
import Fmt
import Encoding.Base58
import Encoding.Hex
import Encoding.Json
import Solana.Bank
import Solana.Verified
import Solana.WarmCode
import Solana.Block
import Solana.Accounts
import Solana.Resume
import Solana.Snapshot
import Solana.LtHash
import Solana.LeaderSchedule
import Solana.Alpenglow
import Solana.Epoch
import Solana.FeeRate
import Solana.EpochSchedule
import Solana.Turbine
import Solana.Leader
import Solana.Table
import Solana.StatusCache
import Ipc
import Parallel
import Prover
import RunBlock
import Asking
import AccountCache
import StakesCache
import Alloc

/-!
# `leansol replay`

Executes blocks against the state a snapshot left, and checks the result
the only way that settles it: the bank hash. After a block, the lattice hash
of all accounts is the parent's with every account the block changed taken
out as it was and put back as it is; hashed with the parent's bank hash, the
number of signatures and the blockhash, it must be the hash in the block's
footer, which the leader computed and signed its shreds over.

The state is the snapshot's store, never written, and an *overlay*: one more
shard of the same kind, holding every account as the replayed blocks left it.
-/

namespace RunReplay

def usage : String :=
  "usage: leansol replay --state DIR --blocks DIR [--count N] [options]\n" ++
  "       leansol replay --state DIR --blocks DIR --live [options]\n" ++
  "\n" ++
  "  --state DIR    the store loaded by `leansol snapshot`\n" ++
  "  --blocks DIR   blocks saved by `leansol block SLOT --save DIR/SLOT.block`, or by a node run with --spool DIR\n" ++
  "  --count N      how many blocks (default 1; with --live, no limit)\n" ++
  "  --live         follow the chain: execute each block in DIR as soon as its parent has been, and take it\n" ++
  "                 as final once a later block's footer proves it is (a certificate signed by enough of the\n" ++
  "                 stake, which is checked); wait for more, fetch the ones that are missing, and save the\n" ++
  "                 state as of the last final block in STATE/live every few minutes, where the next run\n" ++
  "                 with --live goes on from. Blocks are deleted once the state past them is saved. A block\n" ++
  "                 whose bank hash differs is not built on; one the chain makes final stops it. SIGTERM or\n" ++
  "                 SIGINT stops it between blocks, with the state saved as of the last final block.\n" ++
  "  --votes PORT   tell a vote service on 127.0.0.1:PORT (UDP) of each block executed, each block made\n" ++
  "                 final, and the validators of each epoch (written to STATE/replay/signers-EPOCH.bin)\n" ++
  "  --identity FILE with --live: the node's identity key (32 bytes). In the slots the schedule gives it, it\n" ++
  "                 leads: once the vote service finds a window of its ready to be built on (STATE/replay/ready.bin),\n" ++
  "                 it makes each block, executes it, and sends its shreds out; each slot at most once, ever\n" ++
  "                 (the last led is on disk, STATE/replay/led.bin, before its first shred goes)\n" ++
  "  --shadow N     with --live: for every Nth window of four slots, make the block this node would make as\n" ++
  "                 its leader, execute and check it, and say so; nothing is sent or kept. Without --live:\n" ++
  "                 make every Nth block again from its own transactions as this node would lead it, and say\n" ++
  "                 whether all went in and left the accounts as the block did\n" ++
  "  --pass-over-third  with --identity, for a local cluster only: as leader, pass over the third slot of each\n" ++
  "                 window, and make the fourth at once on the second (a test of fast leader handover: a next\n" ++
  "                 leader that starts on the fourth must then switch to the second, with an UpdateParent marker)\n" ++
  "  --transactions FILE  with --live: take the transactions the node's TPU passes on in the ring kept in FILE\n" ++
  "                 (the node's --transactions), and put those that may go in the blocks this node leads\n" ++
  "  --until SLOT   with --live: save the state and stop once this slot is reached\n" ++
  "  --resume       without --live: start from the state --live last saved instead of the snapshot's,\n" ++
  "                 leaving it as it is (not while a run with --live is going)\n" ++
  "  --node A:P     with --live: the running node that says where the chain is and whom to ask for blocks\n" ++
  "                 (default 127.0.0.1:9184)\n" ++
  "  --fetchers N   with --live: processes fetching missing blocks (default 24, at most 1024)\n" ++
  "  --workers N    run the transactions of each block on N processes, each as soon as those it depends on\n" ++
  "                 are kept (default 0: here, one after another)\n" ++
  "  --worker-spin-us N  with --workers: a worker with nothing to do looks for its next transaction for N\n" ++
  "                 microseconds, then sleeps until it is sent one (0: sleeps at once). By default it looks\n" ++
  "                 2,000,000 times, a few milliseconds, as fast as it can\n" ++
  "  --verified-record  with --workers: the versions of programs that passed the verifier are written down\n" ++
  "                 (STATE/replay/verified.bin, kept from run to run), and a worker sent one of them registers it\n" ++
  "                 without verifying it again. Default: each worker verifies each program it reads\n" ++
  "  --shared-code  with --workers: the programs' machine code is shared by this process and the workers: what\n" ++
  "                 one translates the others run. Default: each translates each program it runs itself\n" ++
  "  --shared-code-most N  with --shared-code: once N MB of shared machine code are made (default 4,096), the\n" ++
  "                 programs met since have code of their own in each process; those shared go on adding to theirs\n" ++
  "  --warm-programs  with --workers: the end of a run writes down the programs the workers hold, those called\n" ++
  "                 last first (STATE/replay/warm-programs.bin; with --live, STATE/live), and a start that finds\n" ++
  "                 that file has each worker register them before the first block. Default: each worker\n" ++
  "                 registers a program when it is first sent a transaction that calls it\n" ++
  "  --warm-programs-fork  with --warm-programs: they are registered here before the workers are started, so\n" ++
  "                 that the workers share them with this process (each changes only what it writes to)\n" ++
  "  --warm-code    with --warm-programs-fork and --shared-code: the end of a run also writes down which runs of\n" ++
  "                 those programs' machine code were translated (STATE/replay/warm-code.bin), and a start that\n" ++
  "                 finds that file has the workers translate them again as they start and between their work.\n" ++
  "                 Default: each run is translated when it is first reached\n" ++
  "  --dispatch N   with --workers: how the next transaction to send is picked, the sum of: 1, one free to go\n" ++
  "                 may wait behind others in a worker's ring when no worker is empty; 2, those free to go go\n" ++
  "                 longest chain of others waiting on them first; 4, a worker may have 7 in hand, not 3; 8, one\n" ++
  "                 follows on a worker only behind those it waits for, not behind others it would wait for\n" ++
  "                 for nothing\n" ++
  "                 (default 0: free ones go only to an empty worker, first in the block first)\n" ++
  "  --critical-path  with --workers: after each block, a `timing` line that follows the chain of what the\n" ++
  "                 last transaction kept waited on back to the block's start, and splits its time: the\n" ++
  "                 workers' own, main sending, taking answers in and keeping, answers not read yet, and\n" ++
  "                 transactions free to go not sent; with how long the longest chain and all the work took\n" ++
  "  --conflicts    after each block, a `conflicts` line: how many of its transactions use an account the block\n" ++
  "                 before changed (by a vote account, another, only the fee payer, only sysvars), how many more\n" ++
  "                 wait on those in the block, and how many of them are left, which could have started before the\n" ++
  "                 block before ended. Only counted (each transaction's uses worked out once more)\n" ++
  "  --main-program-stubs  with --workers: the programs of the transactions sent to them are registered here only\n" ++
  "                 as far as which version each is (the workers read and verify them themselves), and read\n" ++
  "                 here when one is first to run here (default: read and verified here too)\n" ++
  "  --program-cache MB  the most code of programs each worker holds registered (default 1024; 0: no bound): beyond\n" ++
  "                 it, those called there least lately are forgotten, and read and verified again when next called.\n" ++
  "                 Approximate: a program counts as its program data account's size; the memory it holds\n" ++
  "                 registered is about 1.2 to 4 times that\n" ++
  "  --reward-workers N  at an epoch's first block, work out the stake rewards in N processes, each a share of\n" ++
  "                 the stake accounts (default 0: in this one, with 32 more reading the accounts ahead; at\n" ++
  "                 most 64). The same rewards either way\n" ++
  "  --blake3 native  the lattice hash's BLAKE3 by BLAKE3 1.8.9's own AVX-512 code (leanc/code/blake3), the same\n" ++
  "                 bytes in far fewer instructions; on a processor without AVX-512, the Lean code (default: lean)\n" ++
  "  --lines        print one line per transaction: its outcome, fee, compute units and balances\n" ++
  "  --follow       without --live: after a block whose hash differs (which is still said), continue from the\n" ++
  "                 block's own hash. Not with --live, which never builds on a block whose hash differs\n" ++
  "  --timing       say where each block's time went\n" ++
  "  --interpret    run every program with the interpreter, none as machine code\n" ++
  "  --token-native MODE  the Token program's commonest instructions as Lean code instead of sBPF, for the one\n" ++
  "                 p-token build mainnet runs (known by its hash), where the outcome is a success and all is as\n" ++
  "                 usual (else the sBPF runs): off (default), on, or shadow: run both ways, keep the sBPF run,\n" ++
  "                 and stop at the first difference in units, logs, return data, accounts or outcome. With it on,\n" ++
  "                 and no workers, each block says how many of its p-token instructions ran natively\n" ++
  "  --certs-aside  with --live: check the certificates that make blocks final in a process of their own, and\n" ++
  "                 go on executing blocks meanwhile (by default the loop checks each before it goes on).\n" ++
  "                 Without --live they are always checked so, ahead of the blocks being executed\n" ++
  "  --check-certs  check here too each certificate that process checks, and stop at the first difference\n" ++
  "  --leader-index as a leader, keep the block's costs with an index of the accounts written (the same\n" ++
  "                 choices; without it each check looks at every account the block has written)\n" ++
  "  --leader-deadline as a leader, leave out the transactions held that have not run when the slot's time\n" ++
  "                 is up, and close the block (without it all held at the slot's start run first)\n" ++
  "  --wake-on-spool with --live: when there is nothing to do, wait for a block to be saved in the blocks\n" ++
  "                 directory (inotify) instead of sleeping 20 ms before looking again\n" ++
  "  --signatures N check every transaction's signatures, in N other processes, and every footer's\n" ++
  "                 certificate (default 3; 0 = not at all). With --live, whose blocks were verified by\n" ++
  "                 whoever saved them and whose certificates are checked as they are relied on, the N\n" ++
  "                 processes only work out what the signature-checking programs' instructions find\n" ++
  "                 (`Bank.precompileCodes`), which they do in either case without --workers, a block ahead\n" ++
  "  --check-precompiles  work out what the signature checkers send for those instructions here too, and\n" ++
  "                 stop at the first difference\n" ++
  "  --trace N      print the log of transaction N of the first block\n" ++
  "  --account-cache GB  keep accounts read from the store decoded in memory, up to GB GiB (0: not at all;\n" ++
  "                 default: a third of the memory available at the start less 8, at most 64; at most half\n" ++
  "                 the machine's; smaller for a while at any save where little memory is left)\n" ++
  "  --account-cache-check  read every account the cache gives from the store too, and stop if they differ\n" ++
  "  --store-hints  before each block runs, ask the kernel to start reading where the store keeps the accounts\n" ++
  "                 the block names that are not held (index pages, then records), all at once, so that the\n" ++
  "                 reads that follow, one at a time, find them in memory (the same is read either way); after\n" ++
  "                 4 blocks in a row with fewer than 16 to ask for, every 16th block only, until one has more\n" ++
  "  --stakes-cache  keep in memory what an epoch's turn reads of every stake account and of the validators they\n" ++
  "                 are delegated to, read once at the start and changed as each block is made final, so that the\n" ++
  "                 turn reads none of them from the store (the same turn either way; about 150 bytes a stake\n" ++
  "                 account). Default: off, the turn reads them, with 32 processes reading ahead of it\n" ++
  "  --warm N       with --live: a stop writes down the addresses of at most N accounts in use (default 2,000,000),\n" ++
  "                 and a start reads them back into the account cache, many at once, before following (0: not)\n" ++
  "  --save-slices US  save the state a slice at a time, each about US microseconds at most, between blocks, rather\n" ++
  "                 than all at once (default 0: at once). The same is saved, at the same slots\n" ++
  "  --save-every N save the state every N blocks made final (with --live, as well as when it is due; without, to\n" ++
  "                 STATE/replay, deleting no block files). For benchmarks and tests of saving\n" ++
  "  --give-back MB  after each save, epoch turn and last block of an epoch's payout, give the system back the\n" ++
  "                 memory of the allocator's free blocks of 8 KiB to 64 MiB past MB MiB in each class (`Alloc.giveBack`;\n" ++
  "                 8 is a good reserve; default off: never). Said in a `mem` line with --live or --timing\n" ++
  "  --keep-blocks DIR  with --live: move the file of each block a save passes into DIR (made if it is not there; on\n" ++
  "                 the file system of --blocks), rather than delete it: every block the run executed, kept\n" ++
  "  --genesis FILE the cluster's genesis (genesis.bin in an Agave ledger), for how long its slots lasted\n" ++
  "                 before a slot-time feature shortened them (default 400 ms, mainnet's, as any genesis\n" ++
  "                 made with the defaults); give it on every run for a cluster whose genesis differs\n"

def fail (message : String) : IO Unit := do
  IO.eprintln s!"leansol replay: {message}"
  Sys.exit 1

/-- (`--wake-on-spool`) An inotify descriptor that a file written and closed in `dir`, or moved there, makes
readable; 0 if there can be none. -/
def spoolWatch (dir : String) : IO UInt64 := do
  let fd ← Sys.syscall 294 0x800 0 0 0 0 0
  if Sys.isErr fd then
    return 0
  let cpath := dir.toUTF8.push 0
  let r ← Sys.syscall 254 fd (Unsafe.addr cpath + 24) 0x88 0 0 0
  if Sys.isErr r then
    Sys.close fd
    return 0
  return fd

/-- Waits at most `ms` for `fd` (`spoolWatch`) to be readable, and takes what it says (the loop then looks at
the directory as it always does). -/
def spoolWait (fd ms : UInt64) : IO Unit := do
  let pfd := ((((ByteArray.emptyWithCapacity 8).push fd.toUInt8).push (fd >>> 8).toUInt8).push (fd >>> 16).toUInt8).push (fd >>> 24).toUInt8
  let pfd2 := (((pfd.push 1).push 0).push 0).push 0
  let _ ← Sys.syscall 7 (Unsafe.addr pfd2 + 24) 1 ms 0 0 0
  let buf := Sys.scratch 4096
  let _ ← Sys.syscall 0 fd (Unsafe.addr buf + 24) 4096 0 0 0

/-- Stops at `slot` for `why`, first saying so in `file` (the status the node publishes, which the site shows
and a watchdog can alert on; "" for none). -/
def stopAt (file : String) (slot : UInt64) (why : String) : IO Unit := do
  if file != "" then
    let _ ← Sys.writeFileAtomic file s!"\{\"slot\": {slot}, \"stopped\": true, \"why\": {Json.quote why}, \"at\": {← Sys.nowMs}}".toUTF8
  fail why

/-- Accounts held in memory as they are now, found by address (`heldAt`). -/
structure Held where
  slots : Array UInt64
  accounts : Array Sbpf.Account
  /-- the bytes of data they hold -/
  bytes : UInt64
  /-- For each account: what it adds to the lattice hash as it is now, where that has been worked out
  (empty where it has not, or the account has changed since). -/
  hashes : Array ByteArray
  /-- For each account: 1 if it has changed since it was last written to a log. -/
  unsaved : Array UInt64
  /-- stake accounts that transactions changed (32 bytes each; see `World.stakeKeys`) -/
  stakes : ByteArray
  /-- how many of them were held, unchanged, when they were last written to a log (`World.save` keeps them,
  so that the blocks after a save do not read them all again) -/
  kept : Nat
  /-- Present address bits for a completed block in `World.below`. Absent on an unfiltered table. -/
  present : Option (Array UInt64) := none

def Held.empty (size : Nat) : Held :=
  ⟨Array.replicate size 0, Array.emptyWithCapacity 1024, 0, Array.emptyWithCapacity 1024, Array.emptyWithCapacity 1024, ByteArray.empty, 0, none⟩

/-- A held table is `Sbpf.accountAt`'s, but each slot holds 32 bits of its address (its last four bytes:
`slotOf` reads others) above the position + 1, which stays below 2^32 as `Sbpf.notFound` does. A slot of
another address is then passed over without reading that account: three reads of memory that is seldom in
the cache (the account in the array, the account, its address), on every lookup of every transaction. -/
@[inline] def heldTag (key : ByteArray) : UInt64 := Wire.u64 key 24 &&& 0xFFFFFFFF00000000

/-- `Sbpf.accountAt` for a held table. -/
def heldAt (slots : Array UInt64) (accounts : Array Sbpf.Account) (key : ByteArray) : Nat := Id.run do
  let first := Sbpf.slotOf key slots.size
  for hi : i in [0:slots.size] do
    let s := slots[(first + i.toUInt64).toNat % slots.size]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi.upper))
    if s == 0 then
      return Sbpf.notFound
    if s &&& 0xFFFFFFFF00000000 == heldTag key then
      let at_ := (s &&& 0xFFFFFFFF).toNat - 1
      if (if h : at_ < accounts.size then (accounts[at_]'h).key == key else false) then
        return at_
  return Sbpf.notFound

/-- `Sbpf.accountLink` for a held table. -/
def heldLink (slots : Array UInt64) (accounts : Array Sbpf.Account) (key : ByteArray) (position : Nat) : Array UInt64 := Id.run do
  let first := Sbpf.slotOf key slots.size
  let tag := heldTag key
  for hi : i in [0:slots.size] do
    let at_ := (first + i.toUInt64).toNat % slots.size
    have : at_ < slots.size := Nat.mod_lt _ (Nat.zero_lt_of_lt hi.upper)
    let s := slots[at_]
    if s == 0 || (s &&& 0xFFFFFFFF00000000 == tag &&
        (if h : (s &&& 0xFFFFFFFF).toNat - 1 < accounts.size then (accounts[(s &&& 0xFFFFFFFF).toNat - 1]'h).key == key else false)) then
      return slots.set at_ (tag ||| (position.toUInt64 + 1))
  return slots

/-- Where the account at `key` is among those held, or `Sbpf.notFound`. -/
def Held.find (l : Held) (key : ByteArray) : Nat := heldAt l.slots l.accounts key

/-- Use a word from the middle of the address: chosen addresses often share their first or last bytes.
A collision only requires the usual full table lookup. -/
@[inline] def layerWord (key : ByteArray) : UInt64 := Wire.u64 key 16

/-- Build the filter once when a block becomes a layer. About eight bits per account, rounded up to
a power of two, so each query uses one word. Forks that share the layer share these bits as well. -/
def Held.seal (l : Held) : Held := Id.run do
  let mut words : UInt64 := 1
  let need := l.accounts.size.toUInt64 / 8 + (if l.accounts.size % 8 == 0 then 0 else 1)
  while words < need do
    words := words * 2
  let mut present : Array UInt64 := Array.replicate words.toNat 0
  for a in l.accounts do
    let word := layerWord a.key
    let i := ((word >>> 6) &&& (words - 1)).toNat
    if h : i < present.size then
      present := present.set i (present[i] ||| ((1 : UInt64) <<< (word &&& 63))) h
  return { l with present := some present }

/-- A clear bit rules out the key; an unsealed table must be searched. -/
@[inline] def Held.mayHave (l : Held) (word : UInt64) : Bool :=
  match l.present with
  | none => true
  | some bits =>
    let i := ((word >>> 6) &&& (bits.size.toUInt64 - 1)).toNat
    if h : i < bits.size then bits[i] &&& ((1 : UInt64) <<< (word &&& 63)) != 0 else true

def Held.hashAt (l : Held) (at_ : Nat) : ByteArray := if h : at_ < l.hashes.size then l.hashes[at_] else ByteArray.empty

/-- A table for `accounts` twice the size of `slots`. -/
def relinked (slots : Array UInt64) (accounts : Array Sbpf.Account) : Array UInt64 := Id.run do
  let mut t : Array UInt64 := Array.replicate (slots.size + slots.size + 1024) 0
  for h : k in [0:accounts.size] do
    t := heldLink t accounts (accounts[k]'h.upper).key k
  return t

/-- Holds an account as it is now, with what it adds to the lattice hash (empty if not known); `changed`
says it differs from what the logs and the snapshot have. -/
def Held.keep (l : Held) (a : Sbpf.Account) (changed : Bool) (hash : ByteArray) : Held :=
  let ⟨slots, accounts, bytes, hashes, unsaved, stakes, kept, present⟩ := l
  let at_ := heldAt slots accounts a.key
  -- (what is held of each account lies side by side: an account held has all of it)
  if h : at_ < accounts.size ∧ at_ < hashes.size ∧ at_ < unsaved.size then
    let before := (accounts[at_]'h.left).data.size.toUInt64
    ⟨slots, accounts.set at_ a h.left, bytes + a.data.size.toUInt64 - before, hashes.set at_ hash h.right.left,
      (if changed then unsaved.set at_ 1 h.right.right else unsaved), stakes, kept, present⟩
  else
    -- (the table is kept at most half full)
    let room := if accounts.size >= slots.size / 2 then relinked slots accounts else slots
    ⟨heldLink room accounts a.key accounts.size, accounts.push a, bytes + a.data.size.toUInt64, hashes.push hash,
      unsaved.push (if changed then 1 else 0), stakes, kept, none⟩

def Held.noteHash (l : Held) (key c : ByteArray) : Held :=
  let ⟨slots, accounts, bytes, hashes, unsaved, stakes, kept, present⟩ := l
  let at_ := heldAt slots accounts key
  ⟨slots, accounts, bytes, (if h : at_ < hashes.size then hashes.set at_ c h else hashes), unsaved, stakes, kept, present⟩

def Held.staked (l : Held) (key : ByteArray) : Held :=
  let ⟨slots, accounts, bytes, hashes, unsaved, stakes, kept, present⟩ := l
  ⟨slots, accounts, bytes, hashes, unsaved, stakes ++ key, kept, present⟩

/-- The store a snapshot left, and what has changed since. Changes stay in memory until `save` writes
them to a log: an account rewritten by every block is then written once. What a block changes is held
apart (`top`) until it is final (`settle`), so that it can be dropped. -/
structure World where
  shards : Array Accounts.Shard
  /-- logs of what has changed since the snapshot, the newest first; `save` writes to the first -/
  overlays : Array Accounts.Shard
  /-- accounts as final blocks left them since the last `save`, and accounts read lately: most of what a
  block touches was touched by the block before it -/
  held : Held
  /-- what each block not yet final under the one being executed changed, the oldest first (`Chain.layers`) -/
  below : Array Held
  /-- what the block being executed changed, and the accounts it read -/
  top : Held
  /-- stake accounts that transactions in final blocks changed since the snapshot (32 bytes each) -/
  stakeKeys : ByteArray
  /-- accounts as the store has them, decoded (`AccountCache`): asked before the store, after all of the above -/
  cache : AccountCache.Cache
  /-- while a save goes on in slices (`Saving`), what was held when it began: the store's from then on, so asked
  before the cache and the store, which may not have those accounts yet (`World.stored`; empty otherwise) -/
  saving : Held

/-- A world over the store `shards` and the logs `overlays`, holding `held`: no blocks below, nothing changed yet,
no account cache, no save going on. What a world is made from elsewhere (the benchmarks in deploy/ec2/bench too), so
that a field added to `World` is added here and nowhere else. -/
def World.over (shards overlays : Array Accounts.Shard) (held : Held) : World :=
  ⟨shards, overlays, held, Array.emptyWithCapacity 0, Held.empty 1024, ByteArray.empty, AccountCache.off, Held.empty 1⟩

def absent (key : ByteArray) : Sbpf.Account := ⟨key, Sbpf.systemProgram, 0, ByteArray.empty, false⟩

def ofRecord (r : ByteArray) : Sbpf.Account :=
  if r.size < Accounts.headerSize || Accounts.recLamports r == 0 then absent (r.extract 0 32)
  else ⟨r.extract 0 32, r.extract 32 64, Accounts.recLamports r, Accounts.recData r, Accounts.recExecutable r⟩

/-- The account at `key` as it is held, if it is. -/
def World.recent (w : World) (key : ByteArray) : Option Sbpf.Account := Id.run do
  let at_ := w.top.find key
  if h : at_ < w.top.accounts.size then
    return some w.top.accounts[at_]
  if w.below.size != 0 then
    let word := layerWord key
    for hk : k in [0:w.below.size] do
      have : k < w.below.size := hk.upper
      let l := w.below[w.below.size - 1 - k]'(by omega)
      if l.mayHave word then
        let at_ := l.find key
        if h : at_ < l.accounts.size then
          return some l.accounts[at_]
  let at_ := w.held.find key
  if h : at_ < w.held.accounts.size then
    return some w.held.accounts[at_]
  return none

/-- The account at `key` as a block not yet final changed or read it (`top`, then `below`, the newest first), if
one did: `recent` without what is held of the final world. -/
def World.above (w : World) (key : ByteArray) : Option Sbpf.Account := Id.run do
  let at_ := w.top.find key
  if h : at_ < w.top.accounts.size then
    return some w.top.accounts[at_]
  if w.below.size != 0 then
    let word := layerWord key
    for hk : k in [0:w.below.size] do
      have : k < w.below.size := hk.upper
      let l := w.below[w.below.size - 1 - k]'(by omega)
      if l.mayHave word then
        let at_ := l.find key
        if h : at_ < l.accounts.size then
          return some l.accounts[at_]
  return none

/-- Stops: the store cannot be read where its index says a record is. That is neither an account that is not
there nor one an older log or the snapshot has: going on with either would run the block on a wrong state. -/
def unreadable (s : Accounts.Shard) (loc : UInt64) : IO Unit := do
  fail s!"the accounts store cannot be read: {← s.fault ByteArray.empty loc}"

/-- The account at `key` as a log has it, or else as the snapshot does (counted in `w.cache`'s counters); none if
its record cannot be read, where `strict` stops the run instead (`unreadable`). -/
def World.fromStoreOr (w : World) (key : ByteArray) (strict : Bool) : IO (Option Sbpf.Account) := do
  for overlay in w.overlays do
    -- (`find` that cannot read the log gives an entry of 0 or no record, and where the record is)
    let (entry, loc, r) ← overlay.find ByteArray.empty key
    if loc != Accounts.none_ then
      if entry == 0 || r.size == 0 then
        if strict then
          unreadable overlay loc
        return none
      w.cache.bump AccountCache.cOverlay 1
      return some (ofRecord r)
  let id := Accounts.shardOf key 0 w.shards.size
  if h : id < w.shards.size then
    let shard := w.shards[id]
    let (entry, found, r) ← shard.find ByteArray.empty key
    if found == Accounts.none_ then
      w.cache.bump AccountCache.cAbsent 1
      return some (absent key)
    if entry == 0 || r.size == 0 then
      if strict then
        unreadable shard found
      return none
    w.cache.bump AccountCache.cSnapshot 1
    return some (ofRecord r)
  else
    w.cache.bump AccountCache.cAbsent 1
    return some (absent key)

/-- The account at `key` as a log has it, or else as the snapshot does; a record that cannot be read stops the run. -/
def World.fromStore (w : World) (key : ByteArray) : IO Sbpf.Account := do
  let r ← w.fromStoreOr key true
  match r with
  | some a => return a
  | none => return absent key

/-- The account at `key` as the store has it: from the cache if it is there (`AccountCache`), else as a log has it,
or else as the snapshot does. With the cache's check on, an account found there is read from the store too, and the
run stops if they differ. -/
def World.stored (w : World) (key : ByteArray) : IO Sbpf.Account := do
  -- (a save going on in slices: what it is writing is the store's from here on, though the log or the cache may not
  -- have it yet; the account as a read from the store gives it, its lattice hash not known)
  let s := w.saving.find key
  if h : s < w.saving.accounts.size then
    let a := w.saving.accounts[s]
    return if a.lamports == 0 then absent a.key else a
  let c := w.cache
  c.bump AccountCache.cLookups 1
  match c.get key with
  | some a =>
    c.bump AccountCache.cHits 1
    if c.check then
      -- (read as if there were no cache, which counts nothing)
      let s ← ({ w with cache := AccountCache.off } : World).fromStore key
      if !(s.key == a.key && AccountCache.same s a) then
        fail s!"the account cache holds {Base58.encode key} as {a.lamports} lamports, {a.data.size} bytes of data, where the store has {s.lamports} lamports, {s.data.size} bytes"
    return a
  | none =>
    if (← c.counter AccountCache.cTimed) != 0 then
      let from_ ← Sys.nowUs
      let a ← w.fromStore key
      c.bump AccountCache.cStoreUs ((← Sys.nowUs) - from_)
      return a
    w.fromStore key

/-- The account at `key` as of now: as held, or as a log has it, or else as the snapshot does. -/
def World.get (w : World) (key : ByteArray) : IO Sbpf.Account := do
  match w.recent key with
  | some a => return a
  | none => w.stored key

/-- Asks the kernel to start reading, without waiting, where the store keeps the accounts at `keys` that are not
held, in the account cache or being saved (`--store-hints`): first, for each, the page of the snapshot's index where
its search starts (or, in a log, the start of its record), all of them; then, from those index entries, the start
of each record in the snapshot. The reads that come after find them in memory, or wait only for what is left,
where one after another would each wait for the disk. A hint alone: nothing is read into the world here, and what
the store gives is the same. `seen` holds the first eight bytes of the keys asked for already (each once).
Returns how many were asked for, and of them how many by the snapshot's index. -/
def World.hint (w : World) (keys : Array ByteArray) (seen0 : Set64) : IO (UInt64 × UInt64 × Set64) := do
  let mut seen := seen0
  let mut later : Array ByteArray := Array.emptyWithCapacity keys.size
  let mut asked : UInt64 := 0
  for key in keys do
    let word := Accounts.Shard.keyOf key 0
    -- (the set is kept at most half full by the caller; one more than it was made for is not asked for)
    if key.size != 32 || seen.contains word || 2 * (seen.count.toUInt64 + 1) > seen.slots.size.toUInt64 then
      continue
    seen := seen.insert word
    if (w.recent key).isSome || w.cache.find key != AccountCache.notFound || w.saving.find key != Sbpf.notFound then
      continue
    asked := asked + 1
    let mut inLog := false
    for overlay in w.overlays do
      if !inLog then
        let loc ← overlay.guess key
        if loc != Accounts.none_ then
          overlay.adviseRecord loc
          inLog := true
    if !inLog then
      let id := Accounts.shardOf key 0 w.shards.size
      if h : id < w.shards.size then
        w.shards[id].adviseIndex key
        later := later.push key
  -- (each touch of the index waits for its page, if it has not come yet; the pages were all asked for above)
  for key in later do
    let id := Accounts.shardOf key 0 w.shards.size
    if h : id < w.shards.size then
      let shard := w.shards[id]
      let loc ← shard.guess key
      if loc != Accounts.none_ then
        shard.adviseRecord loc
  return (asked, later.size.toUInt64, seen)

/-- The keys whose reads a block may ask for first (`World.hint`): with workers, those planned for each
transaction (its own and those its tables give); without, each transaction's own and its tables'. -/
def hintKeys (txs : Array Tx.Transaction) (planned : Array (Array ByteArray)) : Array ByteArray := Id.run do
  let mut keys : Array ByteArray := Array.emptyWithCapacity 1024
  if planned.size != 0 then
    for ks in planned do
      for k in ks do
        keys := keys.push k
    return keys
  for tx in txs do
    for k in tx.message.keys do
      keys := keys.push k
    for l in tx.message.lookups do
      keys := keys.push l.table
  return keys

/-- Fewer accounts than this asked for by a block's hints (`World.hint`) make it a quiet one: once `hintQuiet` blocks
in a row have been, only every `hintEvery`th block asks (the store's pages the blocks read are in memory by then, and
looking each key up costs more than the hints save); one that asks for more starts them all asking again. -/
def hintFew : UInt64 := 16
def hintQuiet : UInt64 := 4
def hintEvery : UInt64 := 16

/-- A set (`Set64`) with room for `n` keys at most half full: a power of two slots, at least 64. -/
def setFor (n : Nat) : Set64 := Id.run do
  let mut size : UInt64 := 64
  while size < 2 * n.toUInt64 + 2 && size < 0x100000000 do
    size := 2 * size
  return Set64.create size.toNat

def heldSlots : Nat := 2097152

/-- How long the log that `save` writes to is. -/
def World.logged (w : World) : UInt64 := if h : 0 < w.overlays.size then w.overlays[0].flushed else 0

/-- With this much held, it is time to `save`. -/
def World.full (w : World) : Bool := w.held.accounts.size >= w.held.kept + 400000 || w.held.bytes > 5000000000

/-- Holds an account as the block being executed leaves it; `changed` says it differs from what the logs and the snapshot have. -/
def World.keep (w : World) (a : Sbpf.Account) (changed : Bool) : World :=
  let ⟨shards, overlays, held, below, top, keys, cache, saving⟩ := w
  -- (an account read from the store, if the cache holds it so, with what it adds to the lattice hash)
  let hash := if changed then ByteArray.empty else cache.hashFor a
  ⟨shards, overlays, held, below, top.keep a changed hash, keys, cache, saving⟩

/-- What the account at `key` adds to the lattice hash, if that is known for its present state (else empty). -/
def World.hashOf (w : World) (key : ByteArray) : ByteArray := Id.run do
  let at_ := w.top.find key
  if at_ < w.top.accounts.size then
    return w.top.hashAt at_
  for hk : k in [0:w.below.size] do
    have : k < w.below.size := hk.upper
    let l := w.below[w.below.size - 1 - k]'(by omega)
    let at_ := l.find key
    if at_ < l.accounts.size then
      return l.hashAt at_
  return w.held.hashAt (w.held.find key)

/-- Notes what the account at `key`, as the block being executed leaves it, adds to the lattice hash. -/
def World.noteHash (w : World) (key : ByteArray) (c : ByteArray) : World :=
  let ⟨shards, overlays, held, below, top, keys, cache, saving⟩ := w
  ⟨shards, overlays, held, below, top.noteHash key c, keys, cache, saving⟩

/-- Notes that a transaction changed the stake account at `key`. -/
def World.staked (w : World) (key : ByteArray) : World :=
  let ⟨shards, overlays, held, below, top, keys, cache, saving⟩ := w
  ⟨shards, overlays, held, below, top.staked key, keys, cache, saving⟩

/-- `get`, remembering what was read. -/
def World.fetch (w : World) (key : ByteArray) : IO (World × Sbpf.Account) := do
  match w.recent key with
  | some a => return (w, a)
  | none =>
    let a ← w.stored key
    return (w.keep a false, a)

/-- What one block changed (a `top`, or the oldest of a chain's layers) is final: it is held as final blocks' changes are. -/
def World.settle (w : World) (l : Held) : World := Id.run do
  let ⟨shards, overlays, held0, below, top, keys, cache, saving⟩ := w
  let mut held := held0
  for h : k in [0:l.accounts.size] do
    if h2 : k < l.unsaved.size ∧ k < l.hashes.size then
      held := held.keep (l.accounts[k]'h.upper) (l.unsaved[k]'h2.left == 1) (l.hashes[k]'h2.right)
  return ⟨shards, overlays, held, below, top, keys ++ l.stakes, cache, saving⟩

/-- Every stake account that may be delegated (some more than once): those the snapshot lists and those
transactions changed since. -/
def World.allStakeKeys (w : World) (m : Snapshot.Manifest) : ByteArray := Id.run do
  let mut keys := m.stakeKeys ++ w.stakeKeys
  for l in w.below do
    keys := keys ++ l.stakes
  return keys ++ w.top.stakes

/-- `a`, its data in an array of its own size if the one it is in has much more room (as one a program grew may):
the cache counts the block of the data's size (`AccountCache.costOf`), and must not hold more memory than that. -/
def tight (a : Sbpf.Account) : IO Sbpf.Account := do
  let room ← Sys.capacityOf a.data
  if room > a.data.size.toUInt64 + 256 then
    return { a with data := a.data.extract 0 a.data.size }
  return a

/-- What `remember` does for at most `most` positions of `held` from `first` on, while the clock (`Sys.nowUs`) is not past
`stopAt` (looked at every 8 positions: a put takes microseconds, with the cache's check on a read of the store too):
the cache, how many accounts were put in, and the next position. `remember` is this for all of them; a save in slices
(`Saving`) does it a part at a time. -/
def rememberPart (store : World) (c0 : AccountCache.Cache) (held : Held) (first most : Nat) (stopAt : UInt64)
    : IO (AccountCache.Cache × UInt64 × Nat) := do
  let mut c := c0
  let mut put : UInt64 := 0
  let mut k := first
  while h : k < held.accounts.size do
    if k - first >= most || ((k - first) % 8 == 7 && (← Sys.nowUs) >= stopAt) then
      break
    let changed := if h2 : k < held.unsaved.size then held.unsaved[k]'h2 != 0 else false
    if !(k >= held.kept || changed) && c.find (held.accounts[k]'h).key != AccountCache.notFound then
      c := c.touch (held.accounts[k]'h).key
    else
      let a0 := held.accounts[k]'h
      -- (as the store reads it back: one with no lamports is no account)
      let a ← if a0.lamports == 0 then pure (absent a0.key) else tight a0
      let noted := held.hashAt k
      let hash := if a.lamports != 0 && noted.size == 2048 then noted else ByteArray.empty
      if c.check then
        let s ← store.fromStore a.key
        if !(s.key == a.key && AccountCache.same s a) then
          fail s!"the account cache was to take {Base58.encode a.key} as {a.lamports} lamports, {a.data.size} bytes of data, where the store has {s.lamports} lamports, {s.data.size} bytes"
        if hash.size == 2048 && hash != LtHash.contribution a.lamports a.data a.executable a.owner a.key then
          fail s!"the account cache was to take {Base58.encode a.key} with a lattice hash that is not its own"
      c := c.put a hash
      put := put + 1
    k := k + 1
  return (c, put, k)

/-- `c` with what the store has now of the accounts `held` holds that are new since the save before or changed since
(`World.save`, once they are written): `AccountCache` takes nothing else. Those held before that save and not changed
since were put in then, and are only marked used, or put in again if the clock has let go of them (as the store
has them still): else the cache would lose the accounts held longest, the most used, just when a save lets go of
`held`. With the cache's check on, each is read from the store (`store`)
and compared, and what it adds to the lattice hash, where that is known, is worked out again and compared; the run
stops if they differ. -/
def remember (store : World) (c0 : AccountCache.Cache) (held : Held) : IO AccountCache.Cache := do
  let (c, put, _) ← rememberPart store c0 held 0 held.accounts.size 0xFFFFFFFFFFFFFFFF
  c.bump AccountCache.cPut put
  (← c.trim).fitMemory

/-- What `World.save` writes for at most `most` positions of `held` from `first` on, while the clock (`Sys.nowUs`) is not
past `stopAt` (looked at every 64 positions): each changed account a record of `slot` appended to `overlay`'s log (`pending`
after what is on disk) and pointed at by its index, `pending` written out each time it reaches 4 MiB: the log, what
is still to be written of it, and the next position. A log that cannot be read where its index points stops the run. -/
def logPart (overlay0 : Accounts.Shard) (pending0 : ByteArray) (held : Held) (slot : UInt64) (first most : Nat) (stopAt : UInt64)
    : IO (Accounts.Shard × ByteArray × Nat) := do
  let mut overlay := overlay0
  let mut pending := pending0
  let mut k := first
  while h2 : k < held.accounts.size do
    if k - first >= most || ((k - first) % 64 == 63 && (← Sys.nowUs) >= stopAt) then
      break
    if h3 : k < held.unsaved.size then
      if held.unsaved[k] != 0 then
        let a := held.accounts[k]'h2
        let r := Accounts.recordFrom (a.key ++ a.owner) 0 32 a.lamports Accounts.noRent slot a.executable a.data 0 a.data.size
        let (entry, loc) ← overlay.locate pending a.key 0
        -- (an entry of 0 is no place in the index: the log cannot be read where it says the account is)
        if entry == 0 then
          fail s!"cannot save the state: the accounts log cannot be read: {← overlay.fault pending loc}"
        else
          overlay ← overlay.point entry (loc == Accounts.none_) (Accounts.Shard.keyOf r 0) (overlay.flushed + pending.size.toUInt64)
        pending := pending ++ r
        if pending.size >= 4194304 then
          overlay ← overlay.flush pending
          pending := ByteArray.emptyWithCapacity 4300000
    k := k + 1
  return (overlay, pending, k)

/-- The memory what is held takes, as the allocator gives it: each account and what it adds to the lattice hash
counted as the cache counts its entries (`AccountCache.costOf`). A hash of 2048 bytes takes 4,160, so the accounts'
data alone (`bytes`) can be less than a third of it. -/
def Held.realBytes (held : Held) : UInt64 := Id.run do
  let mut n : UInt64 := 0
  for hk : k in [0:held.accounts.size] do
    n := n + AccountCache.costOf (held.accounts[k]'hk.upper) (if h : k < held.hashes.size then held.hashes[k]'h else ByteArray.empty)
  return n

/-- Whether what is held stays held after a save (`Held.afterSave`): while there is room, at most a million accounts
taking 2 GB (`realBytes`: their hashes and objects too, not their data alone). -/
def Held.staysAfterSave (held : Held) : Bool := held.accounts.size < 1000000 && held.realBytes < 2000000000

/-- What is held after a save of `held`: the same accounts, now as the log has them, while there is room; else none. -/
def Held.afterSave (held : Held) : Held :=
  if held.staysAfterSave then
    { held with unsaved := Array.replicate held.unsaved.size 0, stakes := ByteArray.empty, kept := held.accounts.size }
  else Held.empty heldSlots

/-- `dst` with the next part of `src` copied into it, as far as `slotsAt` and `at_` have gone: `most` entries of the
table first, then `most` accounts with their hashes; and how far each has gone. -/
def Held.copyPart (src dst : Held) (slotsAt at_ most : Nat) : Held × Nat × Nat := Id.run do
  let ⟨slots0, accounts0, bytes, hashes0, unsaved, stakes, kept, present⟩ := dst
  let mut slots := slots0
  let mut accounts := accounts0
  let mut hashes := hashes0
  let mut s := slotsAt
  let mut k := at_
  if s < src.slots.size then
    let stop := if most >= src.slots.size - s then src.slots.size else s + most
    while s < stop do
      if h2 : s < src.slots.size then
        slots := slots.push src.slots[s]
      s := s + 1
  else
    let stop := if most >= src.accounts.size - k then src.accounts.size else k + most
    while k < stop do
      if h : k < src.accounts.size ∧ k < src.hashes.size then
        accounts := accounts.push (src.accounts[k]'h.left)
        hashes := hashes.push (src.hashes[k]'h.right)
      k := k + 1
  return (⟨slots, accounts, bytes, hashes, unsaved, stakes, kept, present⟩, s, k)

/-- `held` with at most `most` of its accounts and their hashes let go of, from the last, while the clock
(`Sys.nowUs`) is not past `stopAt` (looked at every 256), and its table let go of: what a save in slices does with
what was held once it is the store's (`Saving.work`), so that no slice lets go of a million at once. -/
def Held.letGoPart (held : Held) (most : UInt64) (stopAt : UInt64) : IO Held := do
  -- (every field named, so that a `held` held nowhere else is taken apart, its arrays then let go of in place)
  let ⟨_slots, accounts0, bytes, hashes0, _unsaved, _stakes, kept, _present⟩ := held
  let mut accounts := accounts0
  let mut hashes := hashes0
  let mut n : UInt64 := 0
  while accounts.size != 0 || hashes.size != 0 do
    if n >= most || (n % 256 == 255 && (← Sys.nowUs) >= stopAt) then
      break
    accounts := accounts.pop
    hashes := hashes.pop
    n := n + 1
  return ⟨Array.emptyWithCapacity 0, accounts, bytes, hashes, Array.emptyWithCapacity 0, ByteArray.empty, kept, none⟩

/-- Writes every account that has changed since the last time to the first log, and holds nothing any more. The
records go in the order of `held`, which with workers follows the order answers came in: see `Saving` on why two
runs' logs can differ byte for byte while holding the same accounts. -/
def World.save (w : World) (slot : UInt64) : IO World := do
  -- (taken apart, so that the cache, changed below, is in `cache0` alone)
  let ⟨shards, overlays0, held, below, top, keys, cache0, saving⟩ := w
  if h : overlays0.size = 0 then
    return ⟨shards, overlays0, held, below, top, keys, cache0, saving⟩
  else
    let (written, pending, _) ← logPart (overlays0[0]'(by omega)) (ByteArray.emptyWithCapacity 4300000) held slot 0 held.accounts.size 0xFFFFFFFFFFFFFFFF
    let overlay ← written.flush pending
    -- (a log not written as it should be, or whose index could not grow, does not hold what was held: letting go of
    -- `held` then would have later blocks read older accounts, from the store or the cache, so the run stops)
    if overlay.failed then
      fail s!"cannot save the state: the log of changes could not be written ({overlay.flushed} bytes long, {overlay.used} accounts in its index)"
    let overlays := overlays0.set 0 overlay (by omega)
    -- (the cache, which holds what the store holds, takes what the store now has of the accounts held; and is
    -- turned off, were the save not to stop above, rather than hold what the store may not)
    let cache ← if overlay.failed then pure AccountCache.off else if !cache0.on then pure cache0 else
      remember (World.over shards overlays (Held.empty 1024)) cache0 held
    -- (what was held stays held, now as the log has it, while there is room)
    return ⟨shards, overlays, held.afterSave, below, top, keys, cache, saving⟩

/-! ## Starting warm

A run that starts again finds nothing held and nothing cached, and its first blocks read every account from the
store, one at a time, each read waiting for the disk if its page is not in memory. So a clean stop leaves the
addresses of the accounts in use (`hotKeys`), and the next start reads them back into the cache (`warm`) before it
follows: first many processes at once, so that the disk serves many reads together, then this one from memory.
Only addresses are kept: the accounts are read from the store as it is then, so the file can cost time, never make
an account wrong. -/

def hotMagic : ByteArray := "hotkeys1".toUTF8

def hotKeysFile (dir : String) : String := s!"{dir}/hot-keys.bin"

/-- The addresses of the accounts `w` holds, and then of those its cache does, used lately first, at most `most`:
a tag, how many, the addresses (32 bytes each). -/
def hotKeys (w : World) (most : UInt64) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 65536
  let mut n : UInt64 := 0
  for a in w.held.accounts do
    if n < most && a.key.size == 32 then
      out := out ++ a.key
      n := n + 1
  -- (marked used since the clock's hand passed, then the rest)
  for pass in [0:2] do
    for hk : k in [0:min w.cache.accounts.size w.cache.marks.size] do
      have : k < min w.cache.accounts.size w.cache.marks.size := hk.upper
      let mark := w.cache.marks[k]'(by omega)
      let a := w.cache.accounts[k]'(by omega)
      if n < most && a.key.size == 32 && ((pass == 0 && mark == 2) || (pass == 1 && mark == 1))
          && w.held.find a.key == Sbpf.notFound then
        out := out ++ a.key
        n := n + 1
  return hotMagic ++ Wire.putU64 (ByteArray.emptyWithCapacity 8) n ++ out

/-- The first `most` of the addresses a file of `hotKeys` holds, or of what was read of it (`file`, at least
`hotKeysRead most` bytes of it if it has them); none if it is not one, or is cut short before them. -/
def hotKeysOf (file : ByteArray) (most : UInt64) : ByteArray :=
  if file.size < 16 || file.extract 0 8 != hotMagic then ByteArray.empty
  else
    let n := if Wire.u64 file 8 < most then Wire.u64 file 8 else most
    if n > (file.size.toUInt64 - 16) / 32 then ByteArray.empty else file.extract 16 (16 + 32 * n).toNat

/-- How much of a file of `hotKeys` to read for its first `most` addresses: enough for them, in one of a few
sizes (each a constant, as `Sys.readFileOrWhy` needs; `--warm` is at most 100,000,000), never 4 GiB whatever
`--warm` says; for the default, just enough. -/
def hotKeysRead (most : UInt64) : Nat :=
  if most <= 1000 then 32016 else if most <= 100000 then 3200016 else if most <= 2000000 then 64000016
  else if most <= 10000000 then 320000016 else 3200000016

/-! ### Warm programs (`--warm-programs`)

A worker registers a program the first time it is sent a transaction that calls it: reading its code, parsing
it, and (without `--verified-record`'s record of it) verifying it, while the block waits for that transaction.
After a restart every worker meets every program again. So the end of a run writes down the programs the
workers hold, those called last first, and the next start has each worker register them before the first
block, at the versions the store then holds. Only addresses are kept: a program changed since is registered
as it now is, and one that is no longer a program is left out, so the file can cost time, never change what
a block does. -/

def warmProgramsFile (dir : String) : String := s!"{dir}/warm-programs.bin"

/-- How long `warmPrograms` waits for a worker to take a message, or to answer one, before the run stops (ms). -/
def warmWaitMs : UInt64 := 300000

/-- The most bytes of accounts in one `Parallel.registerMessage` (a program's code is at most 10 MiB more). -/
def warmBatch : UInt64 := 33554432

/-- The programs at `keys` (of the upgradeable loader, as the store has them) registered by each of the workers
of `pool` that run transactions, and here (as versions only with `stubs`, as `step` registers them), before the
first block: the accounts read here, sent to each worker in batches (`Parallel.registerMessage`), and its
answers waited for. At most what the workers keep (`budget`, `Parallel.evictions`: three quarters of it).
Returns the world, the machine, the workers, and the line that says what was done. -/
def warmPrograms (world0 : World) (m0 : Sbpf.Machine) (pool0 : Array Parallel.Worker) (keys : Array ByteArray) (stubs : Bool)
    (budget : UInt64) : IO (World × Sbpf.Machine × Array Parallel.Worker × String) := do
  let started ← Sys.monoMs
  let world := world0
  let mut machine := m0
  let mut pool := pool0
  let txWorkers := if pool.size >= 2 then pool.size - 1 else pool.size
  let goal := if budget == 0 then 0xFFFFFFFFFFFFFFFF else budget / 4 * 3
  let mut code : UInt64 := 0
  let mut batch : Array Sbpf.Account := Array.emptyWithCapacity 256
  let mut batchKeys : Array ByteArray := Array.emptyWithCapacity 128
  let mut batchBytes : UInt64 := 0
  let mut registered : Array ByteArray := Array.emptyWithCapacity keys.size
  let mut messages : UInt64 := 0
  let mut readMs : UInt64 := 0
  let mut hereMs : UInt64 := 0
  let mut waitMs : UInt64 := 0
  let mut failed := ""
  let mut k := 0
  while k <= keys.size && failed == "" do
    let key := if h : k < keys.size then keys[k] else ByteArray.empty
    k := k + 1
    let mut take : Bool := false
    let mut a : Sbpf.Account := Parallel.absent key
    let mut holder : Sbpf.Account := Parallel.absent key
    if key.size == 32 then
      let reading ← Sys.monoMs
      a ← world.get key
      if a.owner == Sbpf.loaderId && Sbpf.loaderKind a == 2 && a.data.size >= 36 then
        -- (read, not kept: what is kept here stays in this process's memory, and a worker that lacks a program
        -- later is sent its code read again, as before)
        holder ← world.get (a.data.extract 4 36)
        if holder.data.size > 45 && Wire.u32 holder.data 0 == 3 && code + holder.data.size.toUInt64 <= goal then
          take := true
      readMs := readMs + ((← Sys.monoMs) - reading)
    let size := a.data.size.toUInt64 + holder.data.size.toUInt64 + 160
    -- (a batch goes when the next would make it too large, and at the end)
    if batchKeys.size != 0 && (k > keys.size || (take && batchBytes + size > warmBatch)) then
      let here ← Sys.monoMs
      let bank : Bank.Bank := ⟨machine, batch, ByteArray.empty, machine.lamportsPerSignature⟩
      machine := if stubs then (bank.withProgramStubs batchKeys).machine else (bank.withPrograms batchKeys false).machine
      hereMs := hereMs + ((← Sys.monoMs) - here)
      -- (to each worker, then each one's answer waited for before the next: were more sent before the answers
      -- were taken, a worker could wait for room to answer while this process waits for room to send)
      let message := Parallel.registerMessage batch batchKeys
      let sending ← Sys.monoMs
      for wi in [0:txWorkers] do
        if hw : wi < pool.size then
          while failed == "" && !(← pool[wi].ask.push 0 message) do
            if (← Sys.monoMs) - sending > warmWaitMs then
              failed := s!"worker {wi} took no message in {warmWaitMs / 1000} s"
            IO.sleep 1
      for wi in [0:txWorkers] do
        if hw : wi < pool.size then
          let mut heard := false
          while failed == "" && !heard do
            let got ← pool[wi].hear.recv 1000
            match got with
            | some m =>
              if m.data.size == 1 && Wire.u8 m.data 0 == 5 then
                heard := true
              else
                failed := s!"worker {wi} answered something else"
            | none =>
              if (← Sys.monoMs) - sending > warmWaitMs then
                failed := s!"worker {wi} did not answer in {warmWaitMs / 1000} s"
      messages := messages + 1
      waitMs := waitMs + ((← Sys.monoMs) - sending)
      for x in batchKeys do
        registered := registered.push x
      batch := Array.emptyWithCapacity 256
      batchKeys := Array.emptyWithCapacity 128
      batchBytes := 0
    if take then
      code := code + holder.data.size.toUInt64
      batch := (batch.push a).push holder
      batchKeys := batchKeys.push key
      batchBytes := batchBytes + size
  if failed != "" then
    fail s!"warming programs: {failed}"
  for wi in [0:txWorkers] do
    if hw : wi < pool.size then
      pool := pool.set wi (pool[wi].warmed machine registered) hw
  let done ← Sys.monoMs
  return (world, machine, pool, s!"programs     warmed {registered.size} programs of {keys.size} ({code / 1048576} MB of code) on {txWorkers} workers in {done - started} ms: read in {readMs} ms, registered here in {hereMs} ms, sent in {messages} messages, the workers registering them in {waitMs} ms")

/-- Waits for child `pid` to end. -/
def waitFor (pid : UInt64) : IO Unit := do
  let st := Sys.scratch 8
  let _ ← Sys.syscall 61 pid (Unsafe.addr st + 24) 0 0 0 0
  pure ()

/-- `w` with the accounts at `keys` (32 bytes each, the most used first) in its cache, as the store has them: first
`helpers` processes read them all from the store, each a share, so that their pages are in memory; then this one
reads them again, in their order, as many as the cache has room for (the rest would only make it let go of the
first, the most used), and puts them in, the last first: the clock's hand, which starts at the first position,
then comes to the least used first. And how long it took, in all and to read them first (ms), and how many records
could not be read: those are left out (a warm start only saves time; were a block to read one, that read stops the
run as any does). (Nothing has been saved since the store was opened, so what it
reads is what the store holds, which is all the cache may take: see `AccountCache`.) -/
def warm (w : World) (keys : ByteArray) (helpers : UInt64) : IO (World × UInt64 × UInt64 × UInt64) := do
  let n := keys.size.toUInt64 / 32
  let step := if helpers > 256 then 256 else helpers
  let started ← Sys.monoMs
  let mut pids : Array UInt64 := Array.emptyWithCapacity 64
  for i in [0:step.toNat] do
    let pid ← Sys.fork
    if pid == 0 then
      Sys.dieWithParent
      let mut k := i.toUInt64
      while k < n do
        let _ ← w.fromStoreOr (keys.extract (32 * k).toNat (32 * k + 32).toNat) false
        k := k + step
      Sys.exit 0
    if !(Sys.isErr pid) then
      pids := pids.push pid
  for pid in pids do
    waitFor pid
  let read ← Sys.monoMs
  let ⟨shards, overlays, held, below, top, stakes, cache0, saving⟩ := w
  let store := World.over shards overlays (Held.empty 1024)
  let mut got : Array Sbpf.Account := Array.emptyWithCapacity 65536
  let mut bytes := cache0.bytes
  let mut unread : UInt64 := 0
  for k in [0:n.toNat] do
    let key := keys.extract (32 * k.toUInt64).toNat (32 * k.toUInt64 + 32).toNat
    -- (one held is newer than the store: none is, at the start, but it would go before the cache anyway)
    if held.find key == Sbpf.notFound then
      let r ← store.fromStoreOr key false
      let (ok, a) := match r with
        | some a => (true, a)
        | none => (false, absent key)
      if !ok then
        unread := unread + 1
      else
        let cost := AccountCache.costOf a ByteArray.empty
        if bytes + cost > cache0.most then
          break
        bytes := bytes + cost
        got := got.push a
  let mut cache := cache0
  for j in [0:got.size] do
    if h : got.size - 1 - j < got.size then
      cache := cache.put (got[got.size - 1 - j]'h) ByteArray.empty
  cache ← cache.trim
  return (⟨shards, overlays, held, below, top, stakes, cache, saving⟩, (← Sys.monoMs) - started, read - started, unread)

/-- The system calls a program file names that the machine does not provide (for diagnosis). -/
def missingCalls (elf : ByteArray) (found0 : String) : String := Id.run do
  let mut found := found0
  let mut i := 1
  while i < elf.size do
    -- "sol_" after a zero
    if i + 5 < elf.size && Wire.u32 elf i == 0x5F6C6F73 && Wire.u8 elf (i - 1) == 0 then
      let mut j := i
      for h : k in [i:elf.size] do
        if elf[k]'h.upper == 0 || k - i >= 48 then
          break
        j := k + 1
      let name := String.fromUTF8! (elf.extract i j)
      let mut known := false
      for n in Sbpf.syscallNames do
        if n == name then
          known := true
      if !known && RunBlock.findAt found.toUTF8 name.toUTF8 0 == found.toUTF8.size then
        found := found ++ " " ++ name
      i := j
    else
      i := i + 1
  return found

def same (a b : Sbpf.Account) : Bool :=
  a.lamports == b.lamports && a.executable == b.executable && a.owner == b.owner && a.data == b.data

def u64 (v : UInt64) : ByteArray := Wire.putU64 (ByteArray.emptyWithCapacity 8) v

/-- The `SlotHashes` sysvar with one more slot at its front: a count, then (slot, hash) pairs, at most 512, in a buffer of fixed size. -/
def slotHashesWith (old : ByteArray) (slot : UInt64) (hash : ByteArray) : ByteArray := Id.run do
  let count := (Wire.u64 old 0).toNat
  let kept := if count >= 512 then 511 else count
  let mut b := u64 (kept + 1).toUInt64 ++ u64 slot ++ hash
  b := old.copySlice 8 b b.size (40 * kept)
  return Sbpf.zeros b (20488 - b.size)

def clockData (slot epochStart epoch leaderEpoch unix : UInt64) : ByteArray :=
  u64 slot ++ u64 epochStart ++ u64 epoch ++ u64 leaderEpoch ++ u64 unix

/-- The (deprecated, still maintained) `RecentBlockhashes` sysvar with a new blockhash at its front: a count, then up to 150 (hash, lamports per signature) pairs, newest first, in a buffer of 6008 bytes. -/
def recentBlockhashesWith (old blockhash : ByteArray) (lamportsPerSignature : UInt64) : ByteArray := Id.run do
  let count := (Wire.u64 old 0).toNat
  let kept := if count >= 150 then 149 else count
  let mut b := u64 (kept + 1).toUInt64 ++ blockhash ++ u64 lamportsPerSignature
  b := old.copySlice 8 b b.size (40 * kept)
  return Sbpf.zeros b (6008 - b.size)

/-- The `SlotHistory` sysvar with one more slot marked as having a block: a
bit for each of the last 1,048,576 slots, and the next slot expected. Slots
skipped since the last block are cleared. Layout: a presence byte, the
number of 64-bit words (16,384), the words, the number of bits, the next slot. -/
def slotHistoryWith (old : ByteArray) (slot : UInt64) : ByteArray := Id.run do
  if old.size < 131097 then
    return old
  let mut b := old
  let next := Wire.u64 old 131089
  if slot > next && slot - next >= 1048576 then
    -- (every bit cleared)
    b := (Sbpf.zeros ByteArray.empty 131072).copySlice 0 b 9 131072
  else
    let mut skipped := next
    while skipped < slot do
      let at_ := 9 + 8 * ((skipped % 1048576) / 64).toNat
      let word := Wire.u64 b at_ &&& ~~~((1 : UInt64) <<< ((skipped % 1048576) % 64))
      b := Sbpf.storeAt b at_ 8 word
      skipped := skipped + 1
  let at_ := 9 + 8 * ((slot % 1048576) / 64).toNat
  b := Sbpf.storeAt b at_ 8 (Wire.u64 b at_ ||| ((1 : UInt64) <<< ((slot % 1048576) % 64)))
  return Sbpf.storeAt b 131089 8 (slot + 1)

def tokenProgram : ByteArray := Base58.decode "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"
def token2022Program : ByteArray := Base58.decode "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb"
def recentBlockhashesSysvar : ByteArray := Base58.decode "SysvarRecentB1ockHashes11111111111111111111"
def slotHistorySysvar : ByteArray := Base58.decode "SysvarS1otHistory11111111111111111111111111"
def incinerator : ByteArray := Bank.incinerator
def alpenglowFeature : ByteArray := Base58.decode "A1pengvuM6JEcyNuTnMqepBKhwHE3N6PmUrdATGawhJS"

/-- The account holding the rewards an epoch can pay, and the one recording when Alpenglow took over. -/
def voteRewardAccount : ByteArray := (Sbpf.findProgramAddress #["vote_reward_account".toUTF8] alpenglowFeature).1
def genesisCertificate : ByteArray := (Sbpf.findProgramAddress #["carlgration".toUTF8] alpenglowFeature).1

/-- Position of `key` among `keys`, or `Sbpf.notFound`. -/
def keyIndex (keys : Array ByteArray) (key : ByteArray) : Nat := Id.run do
  for h : i in [0:keys.size] do
    if keys[i] == key then
      return i
  return Sbpf.notFound

/-- The cluster's epochs, as the bank records them. -/
def scheduleOf (m : Snapshot.Manifest) : EpochSchedule.Schedule := ⟨m.slotsPerEpoch, m.firstNormalEpoch, m.firstNormalSlot⟩

/-- The stakes recorded for an epoch, or none. -/
def stakesOf (m : Snapshot.Manifest) (epoch : UInt64) : Snapshot.EpochStakes := Id.run do
  for e in m.epochStakes do
    if e.epoch == epoch then
      return e
  return ⟨epoch, 0, Array.emptyWithCapacity 0⟩

/-- Where the chain keeps its clock to the nanosecond: an address derived from the Alpenglow feature's. -/
def nanosecondClock : ByteArray := (Sbpf.findProgramAddress #["alpenclock".toUTF8] alpenglowFeature).1

/-- A block read from the directory. -/
structure Waiting where
  slot : UInt64
  /-- the slot of the block it is built on -/
  parent : UInt64
  /-- its id, by which votes name it -/
  id : ByteArray
  /-- the shred version its leader sent it under -/
  version : UInt64
  /-- what its footer says of an earlier block being final (the slot is 0 if it says nothing, or once
  its certificate has proved bad), and whether the certificate has been checked -/
  final : Alpenglow.Certs
  proven : Bool
  block : Block.Contents
  /-- whether it has been executed ahead of being final (see `Chain`) -/
  executed : Bool
  deriving Inhabited

/-- The block saved for `slot`, or one whose `error` says why not. -/
def savedBlock (blocksDir : String) (slot : UInt64) : IO Waiting := do
  let file ← Sys.readFile s!"{blocksDir}/{slot}.block" 0x8000000
  if file.size < 104 + Shred.dataPayload || (file.size - 104) % Shred.dataPayload != 0 then
    return ⟨slot, 0, ByteArray.empty, 0, Alpenglow.parse ByteArray.empty, false,
      { Block.contents (Array.emptyWithCapacity 0) with error := s!"{blocksDir}/{slot}.block is not a saved block" }, false⟩
  let mut shreds : Array ByteArray := Array.emptyWithCapacity ((file.size - 104) / Shred.dataPayload)
  for k in [0:(file.size - 104) / Shred.dataPayload] do
    shreds := shreds.push (file.extract (104 + Shred.dataPayload * k) (104 + Shred.dataPayload * (k + 1)))
  let block := Block.contents shreds
  let first := Shred.parse (file.extract 104 (104 + Shred.dataPayload))
  -- (with fast leader handover's `UpdateParent` marker, the parent it names: in the block's id too)
  let parent := Block.parentOf shreds block
  return ⟨slot, parent, Block.id shreds parent block.parentId, first.version, Alpenglow.parse block.certificates, false, block, false⟩

/-- Position in `waiting` of the block for `slot`, or `Sbpf.notFound`. -/
def waitingAt (waiting : Array Waiting) (slot : UInt64) : Nat := Id.run do
  for h : k in [0:waiting.size] do
    if waiting[k].slot == slot then
      return k
  return Sbpf.notFound

/-- Is `slot` between a waiting block and the block that one is built on, so that the chain passed it by? -/
def skipped (waiting : Array Waiting) (slot : UInt64) : Bool := Id.run do
  for w in waiting do
    if w.parent < slot && slot < w.slot then
      return true
  return false

/-- Which block is final after `slot`'s: the one built on it that leads to a block some footer calls
final. Only footers whose certificates are `proven`
(or only those not checked yet) are listened to, the latest first, and the blocks are followed back by
their ids, down to `id`, that of `slot`'s block (empty if not known). Returns the block's position in
`waiting` and that of the footer, or `Sbpf.notFound`; the latest footer that wants, for some slot, another
block than the one held there; and the slot of a block that is needed to tell, or of one held there that
is not the one wanted (0 if none is known to be). -/
def next (waiting : Array Waiting) (slot : UInt64) (id : ByteArray) (proven : Bool) : Nat × Nat × Nat × UInt64 := Id.run do
  let mut found := Sbpf.notFound
  let mut via := Sbpf.notFound
  let mut missing : UInt64 := 0
  let mut against := Sbpf.notFound
  for h : j in [0:waiting.size] do
    let w := waiting[j]
    if w.proven == proven && (if h2 : via < waiting.size then w.slot > waiting[via].slot else true) then
      -- from the block the footer calls final, back from parent to parent
      let mut s := w.final.finalSlot
      let mut wanted := w.final.finalBlock
      for _ in [0:waiting.size] do
        if s > slot then
          let k := waitingAt waiting s
          if h2 : k < waiting.size then
            if waiting[k].id != wanted then
              if missing == 0 || s < missing then
                missing := s
              if (if h3 : against < waiting.size then w.slot > waiting[against].slot else true) then
                against := j
              s := 0
            else if waiting[k].parent == slot then
              if id.size == 0 || waiting[k].block.parentId == id then
                found := k
                via := j
              s := 0
            else
              wanted := waiting[k].block.parentId
              s := waiting[k].parent
          else
            if missing == 0 || s < missing then
              missing := s
            s := 0
  return (found, via, against, missing)

/-- The validators who can certify `slot`: those of its epoch, worked out anew only when the epoch changes. -/
def signersFor (m : Snapshot.Manifest) (known : Alpenglow.Signers) (slot : UInt64) : Alpenglow.Signers :=
  let epoch := (scheduleOf m).epochOf slot
  if known.epoch == epoch && known.keys.size != 0 then known else Alpenglow.signers epoch (stakesOf m epoch).voters

/-- The validators who can certify `slot`, as the process that checks certificates is sent them (`Prover`): their
epoch, them, and their digest (`Prover.digest`). Worked out anew only when the epoch changes, as `signersFor`'s
signers are (kept in `p`, `Prover.State.knownVoters`). -/
def certValidators (p : Prover.State) (m : Snapshot.Manifest) (slot : UInt64) :
    Prover.State × UInt64 × Array Snapshot.Voter × UInt64 :=
  let epoch := (scheduleOf m).epochOf slot
  if p.knownAny && p.knownEpoch == epoch then (p, epoch, p.knownVoters, p.knownDigest)
  else
    let voters := (stakesOf m epoch).voters
    let d := Prover.digest voters
    ({ p with knownEpoch := epoch, knownVoters := voters, knownDigest := d, knownAny := voters.size != 0 },
     epoch, voters, d)

/-- Asks the process that checks certificates (`Prover`) about those of the blocks waiting, ahead of their being
needed, the lowest slot first: each block whose footer says a block is final, not proven yet, and not asked about
or answered already; while fewer than `Prover.most` requests are out. -/
def askCertsAhead (p0 : Prover.State) (waiting : Array Waiting) (m : Snapshot.Manifest) : IO Prover.State := do
  let mut p := p0
  for _ in [0:Prover.most] do
    if !p.on || p.outSlots.size >= Prover.most then
      return p
    let mut best := Sbpf.notFound
    for hk : k in [0:waiting.size] do
      let x := waiting[k]
      if x.final.finalSlot != 0 && !x.proven && !p.asked x.slot x.id && !p.answered x.slot x.id
          && (if hb : best < waiting.size then x.slot < waiting[best].slot else true) then
        best := k
    if hb : best < waiting.size then
      let x := waiting[best]
      let (p1, epoch, voters, d) := certValidators p m x.final.finalSlot
      let (q, sent) ← p1.check x.slot x.id x.version epoch d voters x.block.certificates
      p := q
      if !sent then
        return p
    else
      return p
  return p

/-- With --live and --certs-aside: the answers come from the process that checks certificates (`Prover`), each
used for the block waiting it is about, whether or not that block's is the one checked now; taken only if checked
with the version and validators it would be checked with here (else that block is asked about again). As when
checked here, a certificate that holds proves its block, and one that does not is ignored (said). With
`checkCerts` each is checked here too (the validators known here are `signers0`), and the run stops at the first
difference (`stopFile`). With the state of the process, the blocks waiting, the validators known here, how many
blocks were proven so, and how many answers were taken. -/
def takeCertAnswers (p0 : Prover.State) (waiting0 : Array Waiting) (signers0 : Alpenglow.Signers) (m : Snapshot.Manifest)
    (checkCerts : Bool) (stopFile : String) : IO (Prover.State × Array Waiting × Alpenglow.Signers × UInt64 × UInt64) := do
  let mut prover ← p0.poll
  let mut waiting := waiting0
  let mut signers := signers0
  let mut proven : UInt64 := 0
  let mut taken : UInt64 := 0
  if prover.answers.size != 0 then
    let mut slots : Array UInt64 := Array.emptyWithCapacity waiting.size
    let mut ids : Array ByteArray := Array.emptyWithCapacity waiting.size
    for x in waiting do
      slots := slots.push x.slot
      ids := ids.push x.id
    let (rest, answers) := prover.answersFor slots ids
    prover := rest
    for hk : k in [0:answers.size] do
      if hw : k < waiting.size then
        let x := waiting[k]
        -- (taken only if checked with the version and validators it would be checked with here; else it is
        -- asked about again)
        let mut verdict : Option Bool := none
        match answers[k] with
        | none => pure ()
        | some a =>
          let (q, epoch, _, d) := certValidators prover m x.final.finalSlot
          prover := q
          if a.fits x.version epoch d then
            verdict := some a.holds
        match verdict with
        | none => pure ()
        | some holds =>
          if checkCerts && x.final.finalSlot != 0 then
            signers := signersFor m signers x.final.finalSlot
            let here := Alpenglow.finalProven x.final signers x.version
            if here != holds then
              stopAt stopFile x.slot s!"slot {x.slot}: the process that checks certificates found its certificate that slot {x.final.finalSlot} is final {if holds then "holds" else "does not hold"}, and here it {if here then "holds" else "does not"}"
          if !x.proven && x.final.finalSlot != 0 then
            taken := taken + 1
            if holds then
              waiting := waiting.set k { x with proven := true } hw
              proven := proven + 1
            else
              IO.println s!"slot {x.slot}: its certificate that slot {x.final.finalSlot} is final does not hold, and is ignored"
              waiting := waiting.set k { x with final := Alpenglow.parse ByteArray.empty } hw
  return (prover, waiting, signers, proven, taken)

/-- Offline: whether the certificate of block `w` (that a block is final) holds. The answer of the process that
checks certificates (`Prover`), asked ahead (`askCertsAhead`) and mostly come by now, is taken only if checked
with the version and validators it would be checked with here (`Prover.Answer.fits`). It is checked here instead
if it was not, if it cannot be sent, or if the process ended or is stuck (said, and the process given up); and
here too with `checkCerts` (the validators known here are `signers0`). With the state of the process, the
validators known here, whether it holds, whether the process's answer was taken, and how the two differ ("" if
they do not). -/
def offlineCert (p0 : Prover.State) (signers0 : Alpenglow.Signers) (m : Snapshot.Manifest) (w : Waiting)
    (checkCerts : Bool) : IO (Prover.State × Alpenglow.Signers × Bool × Bool × String) := do
  let (p1, epoch, voters, d) := certValidators p0 m w.final.finalSlot
  let mut verdict : Option Bool := none
  let mut prover := p1
  if prover.on then
    prover ← prover.poll
    if !prover.asked w.slot w.id && !prover.answered w.slot w.id then
      let (asked, why) ← prover.settle w.slot w.id w.version epoch d voters w.block.certificates Prover.patience
      prover := asked
      if why != "" then
        IO.println s!"slot {w.slot}: {why}"
    let mut waiting_ := true
    while prover.on && waiting_ do
      let (q, a) := prover.take w.slot w.id
      prover := q
      match a with
      | some x =>
        if x.fits w.version epoch d then
          verdict := some x.holds
        waiting_ := false
      | none =>
        if !prover.asked w.slot w.id then
          waiting_ := false
        else
          prover ← prover.wait 50
          let (q2, why) ← prover.health Prover.patience
          prover := q2
          if why != "" then
            IO.println s!"slot {w.slot}: {why}"
            waiting_ := false
  let aside := verdict
  let mut signers := signers0
  let mut differs := ""
  if aside.isNone || checkCerts then
    signers := signersFor m signers w.final.finalSlot
    let here := Alpenglow.finalProven w.final signers w.version
    match aside with
    | some holds =>
      if holds != here then
        differs := s!"slot {w.slot}: the process that checks certificates found its certificate that slot {w.final.finalSlot} is final {if holds then "holds" else "does not hold"}, and here it {if here then "holds" else "does not"}"
    | none => pure ()
    verdict := some here
  let holds := match verdict with
    | some true => true
    | _ => false
  return (prover, signers, holds, aside.isSome, differs)

/-- A process that fetches the blocks of the slots it is sent (8 bytes each, down `requests`): for each it asks
validators for that slot's block, verifies it (its leader's signature, its proof of history, every
transaction signature) and saves it in `blocksDir`, unless it is there already, one at a time, telling the executor of each (`Asking.report`, down `done`, as fetcher
number `me`) as soon as it is through with it: the executor gives a fetcher its next slot when it has
room, so the lowest slot still wanted goes to the first fetcher that is free. -/
def fetcher (blocksDir node : String) (leaders : ByteArray) (requests : UInt64) (me : Nat) (done : UInt64) : IO Unit := do
  let seed ← IO.getRandomBytes 32
  let pubkey := Ed25519.publicKey seed
  let port ← Udp.bind 0 0 20
  Sys.setRecvBuffer port.sock 8388608
  let unknown := Sbpf.zeros ByteArray.empty 32
  let mut candidates := ByteArray.empty
  let mut peers : Array RunBlock.Peer := Array.emptyWithCapacity 0
  let mut learned : UInt64 := 0
  repeat
    let request ← Sys.read requests 8
    if request.size != 8 then
      break
    let slot := Wire.u64 request 0
    let path := s!"{blocksDir}/{slot}.block"
    let mut outcome := Asking.fetchedAlready
    if (← Sys.readFile path 8).size == 0 then
      outcome := Asking.fetchedNot
      -- whom to ask: a new sample of the validators every ten minutes
      let now ← Sys.monoMs
      if now - learned > 600000 || peers.size == 0 then
        let (_, keys, sample, _) ← RunBlock.learn node 24
        candidates := keys
        peers := sample
        learned := now
      -- what earlier attempts at the slot got, by this fetcher or another: a block that validators are slow
      -- to serve arrives over several attempts, where each one alone would run out of time
      let partPath := s!"{blocksDir}/{slot}.part"
      let (already, knownLast) := RunBlock.unpackPart slot (← Sys.readFile partPath 0x8000000)
      let mut before : UInt64 := 0
      for p in already do
        if p.size != 0 then
          before := before + 1
      -- (with the leader known, a shred is kept only if the leader signed its set: one kept from a wrong
      -- peer would otherwise spoil every later attempt)
      let leader := LeaderSchedule.leaderAt leaders slot
      let (got, asked) ← RunBlock.fetchFrom port seed pubkey peers slot 0 4000 already knownLast leader
      peers := asked
      let shreds := got.block
      if shreds.size != 0 then
        let r := if leader.size == 32 then Block.verify shreds leader 0 ByteArray.empty ByteArray.empty
          else Block.verify shreds candidates Wire.bad ByteArray.empty ByteArray.empty
        if r.error != "" then
          IO.eprintln s!"leansol replay: slot {slot} as fetched does not verify: {r.error}"
          Sys.unlink partPath
        else if (← Sys.readFile path 8).size != 0 then
          -- (the node saved it while it was being fetched, or another fetcher did: that copy stays)
          Sys.unlink partPath
        else if !(← Sys.writeFileMode path (RunBlock.pack r unknown unknown shreds) 0x1a4) then
          IO.eprintln s!"leansol replay: cannot write {path}"
        else
          Sys.unlink partPath
          outcome := Asking.fetchedNow
      else if got.have_ > before || got.last != knownLast then
        let _ ← Sys.writeFileMode partPath (RunBlock.packPart got) 0x1a4
    -- (the executor gone: nothing more to do)
    if !(← Sys.writeFully done (Asking.report slot me outcome)) then
      break

/-- An answer of a signature checker: the slot it is for, which part (`codesPart` or `badPart`), its length,
and what it says. -/
def checkerAnswer (slot part : UInt64) (body : ByteArray) : ByteArray :=
  u64 slot ++ u64 part ++ u64 body.size.toUInt64 ++ body

/-- The part of a checker's answer with the codes of the signature-checking programs' instructions
(`Bank.codesAnswer`), sent first, as they are needed before the block runs. -/
def codesPart : UInt64 := 1
/-- The part with how many of the transactions' signatures did not verify, 8 bytes. -/
def badPart : UInt64 := 2

/-- A process that checks signatures. For every slot number it is sent it reads that block and works out
what the signature-checking programs' instructions of its share of the transactions (every `workers`-th)
find (`Bank.codesAnswer`), and answers with that (nothing without `codes`: with workers, the transactions
run on them, which work those out as they go); then, with `signatures`, it checks the signatures of the
same share, and answers with how many did not verify (0 without). Executing a block does not depend on its
signatures, and those instructions depend on nothing but their own bytes, so this is done beside it, on
other cores. -/
def signatureWorker (blocksDir : String) (share workers : Nat) (codes signatures : Bool) (requests answers : UInt64) : IO Unit := do
  repeat
    let request ← Sys.read requests 8
    if request.size != 8 then
      break
    let slot := Wire.u64 request 0
    let block := (← savedBlock blocksDir slot).block
    let found := if codes then Bank.codesAnswer block.transactions share workers else ByteArray.empty
    if !(← Sys.writeFully answers (checkerAnswer slot codesPart found)) then
      break
    let mut bad : UInt64 := if block.error != "" && signatures then 0xFFFFFFFF else 0
    if signatures then
      for h : t in [0:block.transactions.size] do
        if t % workers == share && !(block.transactions[t].verify) then
          bad := bad + 1
    if !(← Sys.writeFully answers (checkerAnswer slot badPart (u64 bad))) then
      break

/-- Reads exactly `n` bytes from `fd`, or fewer at its end or on an error. -/
def readExactly (fd : UInt64) (n : Nat) : IO ByteArray := do
  let mut out := ByteArray.emptyWithCapacity n
  while out.size < n do
    let more ← Sys.read fd (n - out.size)
    if more.size == 0 then
      return out
    out := out ++ more
  return out

/-- Part `part` of a signature checker's answer for `slot`, read from `fd`: the answers before it, for
blocks asked of it and not executed (or executed without reading them), are passed over. `none` if the
checker stopped answering. Only asked for a slot that was asked of the checker, and not yet read. -/
def hearPart (fd slot part : UInt64) : IO (Option ByteArray) := do
  repeat
    let head ← readExactly fd 24
    if head.size != 24 then
      return none
    let n := (Wire.u64 head 16).toNat
    if n > 0x10000000 then
      return none
    let body ← readExactly fd n
    if body.size != n then
      return none
    if Wire.u64 head 0 == slot && Wire.u64 head 8 == part then
      return some body
  return none

/-- Asks the signature checkers for block `w` (unless `asked`, the slot already asked of them ahead, is
its), and ahead for `next`, the block expected after it, if any: they work on it while `w` runs. Returns
the slot asked ahead (0 for none). -/
def askChecks (askChecker : Array UInt64) (asked : UInt64) (w : Waiting) (next : Option Waiting) : IO UInt64 := do
  if askChecker.size == 0 then
    return 0
  if asked != w.slot then
    for fd in askChecker do
      let _ ← Sys.writeFully fd (u64 w.slot)
  match next with
  | some x =>
    if x.slot != w.slot then
      for fd in askChecker do
        let _ ← Sys.writeFully fd (u64 x.slot)
      return x.slot
    return 0
  | none => return 0

def delegatedStakesAccount : ByteArray := (Sbpf.findProgramAddress #["reward_epoch_delegated_stakes".toUTF8] alpenglowFeature).1

/-- A validator's commission as the stakes of `epoch` recorded it, or all ones if they do not record the validator. -/
def commissionIn (m : Snapshot.Manifest) (epoch : UInt64) (vote : ByteArray) : UInt64 := Id.run do
  for v in (stakesOf m epoch).voters do
    if v.vote == vote then
      return v.commission
  return 0xFFFFFFFFFFFFFFFF

/-- The account at `key` as `get` finds it, read only to have the store's pages it lies in in memory: one that
cannot be read is taken for absent (whoever reads it for what it holds, with `get`, stops there). -/
def World.peek (w : World) (key : ByteArray) : IO Sbpf.Account := do
  match w.recent key with
  | some a => return a
  | none =>
    for overlay in w.overlays do
      let (_, loc, r) ← overlay.find ByteArray.empty key
      if loc != Accounts.none_ then
        return ofRecord r
    let id := Accounts.shardOf key 0 w.shards.size
    if h : id < w.shards.size then
      let (_, loc, r) ← w.shards[id].find ByteArray.empty key
      if loc != Accounts.none_ then
        return ofRecord r
    return absent key

/-- `a`'s delegation, lamports and the size of its data, as the turn takes them, if it is delegated stake. -/
def delegatedOf (a : Sbpf.Account) : Option (Epoch.Delegation × UInt64 × Nat) :=
  if a.owner == Bank.stakeProgram && a.lamports != 0 && Epoch.delegated a.data then some (Epoch.delegation a.data, a.lamports, a.data.size)
  else none

/-- The stake account at `key` as the turn takes it (`delegatedOf`), as `world` has it. With a stakes cache (`sc`
not 0, `--stakes-cache`): as a block not yet final left it, if one did, else as the cache has it, else (not there,
counted) read from the world; the same either way. -/
def stakeAt (sc : UInt64) (world : World) (key : ByteArray) : IO (Option (Epoch.Delegation × UInt64 × Nat)) := do
  if sc != 0 then
    match world.above key with
    | some a =>
      StakesCache.bump sc StakesCache.cAbove
      return delegatedOf a
    | none =>
      match ← StakesCache.stakeOf sc key with
      | some s =>
        StakesCache.bump sc StakesCache.cHits
        return s
      | none => StakesCache.bump sc StakesCache.cFallback
  return delegatedOf (← world.get key)

/-- The account at `key` (a validator's, which a delegation names) as `world` has it; with a stakes cache (`sc` not 0),
as `stakeAt` finds a stake account. -/
def voterAt (sc : UInt64) (world : World) (key : ByteArray) : IO Sbpf.Account := do
  if sc != 0 then
    match world.above key with
    | some a =>
      StakesCache.bump sc StakesCache.cVAbove
      return a
    | none =>
      match ← StakesCache.voteOf sc key with
      | some a =>
        StakesCache.bump sc StakesCache.cVHits
        return a
      | none => StakesCache.bump sc StakesCache.cVFallback
  world.get key

/-- Sets bit `p` of the bits at `m`. -/
def markBit (m p : UInt64) : IO Unit := do
  let at_ := m + p / 8
  Mem.store8 at_ ((← Mem.load8 at_) ||| ((1 : UInt64) <<< (p &&& 7)))

/-- Bit `p` of the bits at `m`. -/
def markedBit (m p : UInt64) : IO Bool := do
  return ((← Mem.load8 (m + p / 8)) >>> (p &&& 7)) &&& 1 != 0

/-- What a turn with a stakes cache (`sc`, not 0) needs to take a stake account from the cache's record in place, with
nothing of it copied out (`turnCached`, `splitWork`): memory with a bit for each of the cache's stake records and then
for each of its vote records, set where a block of `world` not yet final has that account (such an account is taken as
`stakeAt` and `voterAt` take it, from the block); then a word for each vote record, where the turn's validator with that
address is among its validators, plus one (0 while there is none). Returns its address, where the vote records' bits
start, where their words do, and its length; all 0 with no cache, or no memory for it (then the turn takes each stake
account by `stakeAt`). -/
def turnMarks (sc : UInt64) (world : World) : IO (UInt64 × UInt64 × UInt64 × UInt64) := do
  if sc == 0 then
    return (0, 0, 0, 0)
  let stakes ← StakesCache.count sc
  let votes ← StakesCache.voteCount sc
  let voteBits := (stakes / 64 + 1) * 8
  let words := voteBits + (votes / 64 + 1) * 8
  let len := (words + 8 * votes + 4095) &&& 0xFFFFFFFFFFFFF000
  let m ← StakesCache.mapped len
  if m == 0 then
    return (0, 0, 0, 0)
  for l in world.below.push world.top do
    for a in l.accounts do
      let p ← StakesCache.findStake sc a.key
      if p != StakesCache.notFound then
        markBit m p
      let q ← StakesCache.findVote sc a.key
      if q != StakesCache.notFound then
        markBit (m + voteBits) q
  return (m, voteBits, words, len)

/-- How many words the turn keeps of each delegated stake account (`turnCached`, `splitWork`), in an array of numbers
and no object of its own: where its address is among the turn's (`keys`), its delegation's stake, activation,
deactivation and credits, its lamports, what its size must hold, its stake effective in the epoch that ended, and
where its validator is among the turn's, with 2^32 more if any of its stake was effective or activating. -/
def turnFlat : UInt64 := 9

/-- A block made final (at `slot`, what it changed in `l`) changes the stakes cache `sc` as it changes the world
(`World.settle`); one with no memory for it is dropped, and said so. -/
def settleStakes (sc slot : UInt64) (l : Held) : IO Unit := do
  if !(← StakesCache.settle sc l.accounts l.unsaved) then
    IO.println s!"slot {slot}: stakes cache: no memory for what the block changed: dropped, an epoch's turn reads the stake accounts from the store"

/-- What a stakes cache (`sc`) says of the turn's asking: how many stake and vote accounts it gave, how many blocks not
yet final did, and how many were read from the world. -/
def stakesLine (sc : UInt64) : IO String := do
  if sc == 0 then
    return ""
  return s!"; stakes cache: {← StakesCache.counter sc StakesCache.cHits} stake accounts from it, {← StakesCache.counter sc StakesCache.cAbove} from blocks not yet final, {← StakesCache.counter sc StakesCache.cFallback} read; validators {← StakesCache.counter sc StakesCache.cVHits}, {← StakesCache.counter sc StakesCache.cVAbove}, {← StakesCache.counter sc StakesCache.cVFallback} read"

/-- How many processes read ahead of `turn` (`readAhead`). Each has one read of the store in flight at a time. -/
def readers : Nat := 32

/-- Reads the `share`th of every `readers` stake accounts at `keys`, in order, with the validator each is
delegated to the first time this share meets it (`readAhead`). -/
def readShare (world : World) (keys : ByteArray) (share : Nat) : IO Unit := do
  let mut voters : Array Sbpf.Account := Array.emptyWithCapacity 1024
  let mut voterSlots : Array UInt64 := Array.replicate 65536 0
  let mut k := share
  while k < keys.size / 32 do
    let a ← world.peek (keys.extract (32 * k) (32 * k + 32))
    if a.owner == Bank.stakeProgram && a.lamports != 0 && Epoch.delegated a.data then
      let voter := (Epoch.delegation a.data).voter
      if Sbpf.accountAt voterSlots voters voter == Sbpf.notFound then
        voterSlots := Sbpf.accountLink voterSlots voters voter voters.size
        voters := voters.push (← world.peek voter)
    k := k + readers

/-- Whether this process's parent is still `parent`. A process that `dieWithParent` makes end with its parent
asks this right after: one whose parent ended before it asked was never to be told, and must end itself. -/
def parentIs (parent : UInt64) : IO Bool := do
  return (← Sys.syscall 110 0 0 0 0 0 0) == parent

/-- Starts `readers` processes that read the stake accounts at `keys`, and the validator each is delegated to,
as `turn` is about to, each every `readers`-th of them in the same order: so that many reads of the store are in
flight at once, ahead of `turn`'s, which then finds what it reads in memory. On mainnet most of the 1.3 million
lie each in a page of the store of its own that is not in memory, and `turn` alone waited on the disk for each
in turn (80 s at the start of epoch 1107, the disk doing one read at a time). They read the world as it is now,
as `turn` does, and only leave the pages in memory: nothing they read comes back. They run at the lowest
priority, so that `turn` loses no core to them when what they read is in memory already.

This process starts one, which starts the others: a fork copies the page tables of all the memory this one
holds (a second's work for 32 of a node's 3.5 GB), and `turn` waits for one alone. Returns it (none if it could
not be started: `turn` then reads what they would have); the others end with it, also one started just as it
was being stopped (`parentIs`). -/
def readAhead (world : World) (keys : ByteArray) : IO (Array UInt64) := do
  if keys.size / 32 < 4096 then
    return #[]
  let me ← Sys.getpid
  let pid ← Sys.fork
  if pid == 0 then
    Sys.dieWithParent
    if !(← parentIs me) then
      Sys.exit 0
    -- (setpriority(PRIO_PROCESS, 0, 19): the others inherit it)
    let _ ← Sys.syscall 141 0 0 19 0 0 0
    let first ← Sys.getpid
    for share in [1:readers] do
      if (← Sys.fork) == 0 then
        Sys.dieWithParent
        if !(← parentIs first) then
          Sys.exit 0
        readShare world keys share
        Sys.exit 0
    readShare world keys 0
    -- (the others are this one's children: it waits for them all, wait4(-1, NULL, 0, NULL), until none is left, ECHILD)
    while Sys.errno (← Sys.syscall 61 0xFFFFFFFFFFFFFFFF 0 0 0 0 0) != 10 do
      pure ()
    Sys.exit 0
  return if Sys.isErr pid then #[] else #[pid]

/-- Ends the processes `readAhead` started (those not through yet have nothing left to do), and waits for the
one it started itself (the others are killed with it). -/
def stopReading (pids : Array UInt64) : IO Unit := do
  for pid in pids do
    Sys.kill pid 9
    -- wait4(pid, NULL, 0, NULL), again if a signal cut it short
    while Sys.errno (← Sys.syscall 61 pid 0 0 0 0 0) == 4 do
      pure ()

/-- A stakes cache (`StakesCache`, `--stakes-cache`) of `world` as it is now, with no block above the final ones: every
stake account the run lists (`World.allStakeKeys`), the account of each validator they are delegated to, and those of
the validators of the epochs whose stakes `manifest` records; read with `readers` processes reading ahead, as the
turn reads them (`readAhead`). Returns its address, or 0 if there was no memory for it (the turn then reads the
accounts from the world), and a line saying what it holds and how long it took to make. -/
def buildStakes (world : World) (manifest : Snapshot.Manifest) : IO (UInt64 × String) := do
  let started ← Sys.monoMs
  let keys := Epoch.distinct (world.allStakeKeys manifest)
  let count := keys.size / 32
  let h ← StakesCache.create count 4096
  if h == 0 then
    return (0, "stakes cache: no memory for it: an epoch's turn reads the stake accounts from the store")
  let reading ← readAhead world keys
  let mut delegated : Nat := 0
  let mut ok := true
  for k in [0:count] do
    let a ← world.get (keys.extract (32 * k) (32 * k + 32))
    ok := (← StakesCache.putStake h a) && ok
    if StakesCache.isDelegated a then
      delegated := delegated + 1
      let voter := (Epoch.delegation a.data).voter
      if (← StakesCache.findVote h voter) == StakesCache.notFound then
        ok := (← StakesCache.putVote h (← world.get voter)) && ok
  stopReading reading
  for stakes in manifest.epochStakes do
    for v in stakes.voters do
      if (← StakesCache.findVote h v.vote) == StakesCache.notFound then
        ok := (← StakesCache.putVote h (← world.get v.vote)) && ok
  if !ok then
    StakesCache.drop h
    return (0, "stakes cache: no memory for all of it: an epoch's turn reads the stake accounts from the store")
  return (h, s!"stakes cache {Fmt.thousands count.toUInt64} stake accounts ({Fmt.thousands delegated.toUInt64} delegated), {Fmt.thousands (← StakesCache.voteCount h)} validators' accounts: {(← StakesCache.used h) / 1048576} MB, read in {(← Sys.monoMs) - started} ms")

/-- With `on` (`--stakes-cache`), `buildStakes`, saying what it made; else no stakes cache (0). -/
def stakesFor (on : Bool) (world : World) (manifest : Snapshot.Manifest) : IO UInt64 := do
  if !on then
    return 0
  let (h, line) ← buildStakes world manifest
  IO.println line
  return h

/-- What a validator admitted to the next epoch pays for it, burned, in mainnet's slots of 200 ms (since slot
454,896,000): 0.8 SOL. A turn charges what the slot params of the epoch's first block say (`Epoch.admissionFee`);
this is what tests and benches with no slot params of their own pass. -/
def admissionLamports : UInt64 := 800000000

/-- The most validators admitted to an epoch (Agave's `MAX_ALPENGLOW_VOTE_ACCOUNTS`, SIMD-0357). -/
def maxAdmitted : Nat := 2000

/-- The stake `rank` places down in `stakes`, largest first (index `rank` of them sorted that way; 0 if there
are no more than `rank`): the largest value at least `rank + 1` of them reach, found by halving the range of
values (64 rounds, each a pass over them). -/
def stakeAtRank (stakes : Array UInt64) (rank : Nat) : UInt64 := Id.run do
  if stakes.size <= rank then
    return 0
  let mut lo : UInt64 := 0
  let mut hi : UInt64 := 0xFFFFFFFFFFFFFFFF
  while lo < hi do
    let mid := lo + (hi - lo) / 2 + 1
    let mut reach : Nat := 0
    for s in stakes do
      if s >= mid then
        reach := reach + 1
    if reach > rank then
      lo := mid
    else
      hi := mid - 1
  return lo

/-- Of `validators`, whose stake in the new epoch is `after`, those admitted to the epoch after `ended`'s
next one (`turn`): a vote account in today's layout with a BLS key, stake, and enough lamports to pay its
admission and still hold its account; of those, when there are more than `maxAdmitted`, only the ones with
more stake than the first left out, largest first (so none of the stake the last place goes to, ties
included: Agave's `VoteAccounts::clone_and_filter_for_vat`, v4.4.2); in order of address. With them, whether each validator is admitted,
and its terms, four words a validator (zeros for one not admitted): its commission as it stood an epoch or
two ago, and its last entry of credits. -/
def admission (machine : Sbpf.Machine) (manifest : Snapshot.Manifest) (ended epoch fee : UInt64) (validators : Array Sbpf.Account)
    (after : Vector UInt64 validators.size) : Array Nat × (Vector Bool validators.size) × (Vector UInt64 (4 * validators.size)) := Id.run do
  let mut admitted : Array Nat := Array.emptyWithCapacity 1024
  let mut isAdmitted : Vector Bool validators.size := Vector.replicate validators.size false
  for h : v in [0:validators.size] do
    have hv : v < validators.size := h.upper
    let a := validators[v]
    if a.owner == Bank.voteProgram && a.data.size == 3762 && Wire.u32 a.data 0 == 3 && Wire.u8 a.data 144 == 1 && after[v] != 0
        && a.lamports >= machine.rentMinimum 3762 + fee then
      -- (kept in order of address, as one of the accounts below lists them: moved down past those after it)
      let mut at_ := admitted.size
      admitted := admitted.push v
      while at_ > 0 do
        if h2 : at_ < admitted.size then
          let u := admitted[at_ - 1]'(by omega)
          if h3 : u < validators.size then
            if Alpenglow.keyBefore a.key validators[u].key then
              admitted := (admitted.set at_ u).set (at_ - 1) v (by simp only [Array.size_set]; omega)
              at_ := at_ - 1
              continue
        break
      isAdmitted := isAdmitted.set v true
  -- (more than may be admitted: the stake of the first left out, largest first, and every validator with no
  -- more than that is out, so that two with the same stake are never told apart by address, which can be ground)
  if admitted.size > maxAdmitted then
    let mut stakes : Array UInt64 := Array.emptyWithCapacity admitted.size
    for v in admitted do
      if h : v < validators.size then
        stakes := stakes.push after[v]
    let floor := stakeAtRank stakes maxAdmitted
    let mut kept : Array Nat := Array.emptyWithCapacity maxAdmitted
    for v in admitted do
      if h : v < validators.size then
        if after[v] > floor then
          kept := kept.push v
        else
          isAdmitted := isAdmitted.set v false
    admitted := kept
  -- (each admitted validator's commission, as it stood an epoch or two ago, and its last entry of credits)
  let mut terms : Vector UInt64 (4 * validators.size) := Vector.replicate (4 * validators.size) 0
  for v in admitted do
    if h : v < validators.size then
      let a := validators[v]
      let earlier := commissionIn manifest ended a.key
      let later := if earlier != 0xFFFFFFFFFFFFFFFF then earlier else commissionIn manifest epoch a.key
      terms := terms.set (4 * v) (if later != 0xFFFFFFFFFFFFFFFF then later else Wire.u16 a.data 132) (by omega)
      let credits := (Alpenglow.VoteState.parse a.data).credits
      if credits.size >= 24 then
        for h3 : i in [0:3] do
          have : i < 3 := h3.upper
          terms := terms.set (4 * v + 1 + i) (Wire.u64 credits (credits.size - 24 + 8 * i)) (by omega)
  return (admitted, isAdmitted, terms)

/-- The rest of `turn` once every stake account's reward is known: `rows` (56 bytes each, in the order of the
stake accounts), their sum `stakeRewards`, and what each validator keeps of them (`kept`). Writes the accounts,
works out the supply, groups the rewards by the block that pays each, and gives the next epoch's stakes.
`hashes` holds each row's `Epoch.partitionHash` (8 bytes a row) where that was worked out already (`turnSplit`);
empty, it is worked out here. `staked` is how many stake accounts were delegated (for the line printed). -/
def turnClose (world : World) (machine : Sbpf.Machine) (manifest : Snapshot.Manifest) (epoch supply height : UInt64)
    (blockhash : ByteArray) (perBlock fee : UInt64) (oldHistory : Sbpf.Account) (history : ByteArray) (validators : Array Sbpf.Account)
    (before after kept : Vector UInt64 validators.size) (admitted : Array Nat) (rows hashes : ByteArray) (stakeRewards : UInt64)
    (staked : Nat) : IO (Array Sbpf.Account × UInt64 × ByteArray × Array UInt64 × Snapshot.EpochStakes) := do
  let ended := epoch - 1
  let admission := fee
  -- ---- the accounts written: the admitted validators' stakes of the epoch that ended, on record
  let mut listing := Wire.putU64 (Wire.putU64 (ByteArray.emptyWithCapacity (16 + 40 * admitted.size)) ended) admitted.size.toUInt64
  for v in admitted do
    if h : v < validators.size then
      listing := Wire.putU64 (listing ++ validators[v].key) before[v]
  let mut writes : Array Sbpf.Account := Array.emptyWithCapacity (admitted.size + 16)
  -- (this account and the budget's below hold what their size requires, and at least a lamport where rent is
  -- free: Agave's `get_minimum_balance_for_rent_exemption`)
  let listingLamports := max (machine.rentMinimum 80016) 1
  writes := writes.push ⟨delegatedStakesAccount, Sbpf.systemProgram, listingLamports, listing, false⟩
  -- each admitted validator pays its admission, which is burned, and collects its commission, unless it names
  -- another address to collect it: a system account that the commission leaves able to hold itself, or
  -- the incinerator; anything else, and the commission is not paid
  let mut ashes ← world.get Bank.incinerator
  ashes := { ashes with lamports := ashes.lamports + admission * admitted.size.toUInt64 }
  let mut paid : UInt64 := 0
  let mut burned : UInt64 := 0
  -- (the other addresses, and what is owed to each)
  let mut owed : Array (ByteArray × UInt64) := Array.emptyWithCapacity 8
  for v in admitted do
    if h : v < validators.size then
      let a := validators[v]
      let collector := a.data.extract 68 100
      writes := writes.push { a with lamports := a.lamports - admission + (if collector == a.key then kept[v] else 0) }
      if collector == a.key then
        paid := paid + kept[v]
      else if kept[v] != 0 then
        let mut fresh := true
        for j in [0:owed.size] do
          if h2 : j < owed.size then
            if owed[j].1 == collector then
              owed := owed.set j (collector, owed[j].2 + kept[v])
              fresh := false
        if fresh then
          owed := owed.push (collector, kept[v])
  for entry in owed do
    let (collector, due) := entry
    let mut at_ := writes.size
    for h : w in [0:writes.size] do
      if (writes[w]'h.upper).key == collector then
        at_ := w
    let account ← if h : at_ < writes.size then pure writes[at_] else world.get collector
    if collector == Bank.incinerator then
      ashes := { ashes with lamports := ashes.lamports + due }
    else if account.owner != Sbpf.systemProgram || Bank.reserved collector
        || (account.lamports == 0 && due < machine.rentMinimum account.data.size) then
      burned := burned + due
    else
      paid := paid + due
      let richer := { account with lamports := account.lamports + due }
      writes := if h : at_ < writes.size then writes.set at_ richer else writes.push richer
  let incinerated := ashes.lamports - (← world.get Bank.incinerator).lamports - admission * admitted.size.toUInt64
  writes := writes.push ashes
  -- the rewards about to be paid, on record: from which block on, over how many, and how much of the
  -- budget of the epoch that ended has gone out
  -- (`perBlock` rewards to a block, as many as the slot time of the epoch's first block allows (`Epoch.rewardsPerBlock`),
  -- in one block at least and in no more than a tenth of a normal epoch's; in one block in a warm-up epoch:
  -- `Epoch.rewardBlocks`. That is never more than the rewards, plus one: the `min` changes nothing, and only
  -- tells the prover how few blocks it is)
  let blocks := (Epoch.rewardBlocks (scheduleOf manifest) epoch (rows.size / 56).toUInt64 perBlock).toNat
  let partitions := min blocks (rows.size / 56 + 1)
  let oldRewards ← world.get Sbpf.epochRewardsSysvar
  let oldBudget ← world.get voteRewardAccount
  let mut record := Wire.putU64 (Wire.putU64 (ByteArray.emptyWithCapacity 81) (height + 1)) partitions.toUInt64 ++ blockhash
  record := Wire.putU64 (Wire.putU64 (Sbpf.zeros record 16) (Wire.u64 oldBudget.data 0)) (paid + incinerated + burned)
  writes := writes.push { oldRewards with data := record.push 1 }
  -- the new epoch's budget, from the supply as these rewards will leave it; the old one stays beside it
  let budget := Epoch.budget manifest.regimes manifest.inflationFrom manifest.inflation (scheduleOf manifest) epoch (supply + paid + stakeRewards)
  let mut state := Wire.putU64 (Wire.putU64 (Wire.putU64 (ByteArray.emptyWithCapacity 49) budget) manifest.slotsPerEpoch) epoch
  state := if oldBudget.data.size >= 24 then state.push 1 ++ oldBudget.data.extract 0 24 else state.push 0
  let budgetLamports := max (machine.rentMinimum state.size) 1
  writes := writes.push ⟨voteRewardAccount, Sbpf.systemProgram, budgetLamports, state, false⟩
  writes := writes.push { oldHistory with data := history }
  -- (the two accounts made here hold what their size requires: the supply moves if that has changed)
  let oldListing ← world.get delegatedStakesAccount
  let supplyNow := supply + paid + incinerated + (listingLamports - oldListing.lamports) + (budgetLamports - oldBudget.lamports)
  -- ---- the stake rewards, grouped by the block that pays each (every reward falls to one of the blocks)
  let mut which : Array Nat := Array.emptyWithCapacity (rows.size / 56)
  let mut starts : Vector UInt64 (partitions + 1) := Vector.replicate (partitions + 1) 0
  for k in [0:rows.size / 56] do
    -- (`Epoch.partition`, its hash worked out already or here)
    let p := (if hashes.size == 0 then Epoch.partitionAt blockhash rows (56 * k) partitions.toUInt64
      else Fast.mulHi partitions.toUInt64 (Wire.u64 hashes (8 * k))).toNat
    which := which.push p
    if h : p < partitions then
      starts := starts.set (p + 1) (starts[p + 1]'(by omega) + 1) (by omega)
  for h : p in [0:partitions] do
    have : p < partitions := h.upper
    starts := starts.set (p + 1) (starts[p + 1]'(by omega) + starts[p]'(by omega)) (by omega)
  let mut place := starts
  let mut grouped := Sbpf.zeros (ByteArray.emptyWithCapacity rows.size) rows.size
  for h : k in [0:which.size] do
    let p := which[k]'h.upper
    if h2 : p < place.size then
      grouped := rows.copySlice (56 * k) grouped (56 * place[p]).toNat 56
      place := place.set p (place[p] + 1)
  -- ---- the stakes of the epoch after this one: the admitted validators, with their stake in this one
  let mut voters : Array Snapshot.Voter := Array.emptyWithCapacity admitted.size
  let mut total : UInt64 := 0
  for v in admitted do
    if h : v < validators.size then
      let a := validators[v]
      voters := voters.push ⟨a.key, a.data.extract 4 36, after[v], a.data.extract 145 193, a.data.extract 100 132, Wire.u16 a.data 132⟩
      total := total + after[v]
  IO.println s!"epoch {epoch}: {staked} stake accounts, {admitted.size} validators admitted; {Fmt.thousands (paid + incinerated + burned)} lamports of commission and {Fmt.thousands stakeRewards} of stake rewards, the latter to {rows.size / 56} accounts over {partitions} blocks; the epoch's budget is {Fmt.thousands budget}"
  return (writes, supplyNow, grouped, starts.toArray, ⟨epoch + 1, total, voters⟩)

/-! ### The turn's stake rewards in processes of their own (`--reward-workers`)

`turnSplit` works out what `turn` does with the stake accounts cut in `workers` shares, each a run of them in
order, each worked through by a process of its own, forked from this one so that it sees the accounts as they
are now; this process puts together what they find, in the order of the shares, between three phases:

- A: each reads its stake accounts and the delegations, and the stake of each in the epoch that ended; it sends
  back the cluster's effective, activating and deactivating stake in it, as far as its share goes, and the
  validators it met, in the order it met them, with the stake delegated to each. Here they are put together:
  the validators in the order the shares met them (the order `turn` meets them in, one after another), and the
  stake history with the epoch that ended (`Epoch.historyWith`), from the three sums;
- B: each works out the stake of each delegation in the new epoch, by that history, and sends back the stake
  delegated to each of its validators in it. Here: the validators admitted, and their terms (`admission`);
- C: each works out the reward of each of its stake accounts (`Epoch.reward`) with the validators' terms and
  stake in the epoch that ended, and sends back the rows of those due (as `turn` makes them), what
  `Epoch.partition` hashes for each (`Epoch.partitionHash`), their sum, and what each validator keeps.

Sums of stake saturate (`Alpenglow.saturating`), the others wrap: either way they come out the same whatever
order they are added in, so the totals are those `turn` adds up one stake account after another; the rows,
put one share after another, are `turn`'s, in its order; `turnClose` does the rest. Every output is the same,
byte for byte.

What goes back and forth is in memory the processes share (mapped before the first fork; a page is made only
once it is written): per process 64 bytes of sums (`Split.ctl`); what this process sends them (`Split.glob`): the
three sums of phase A, then 48 bytes a validator (admitted, its terms, the stake delegated to it in the epoch
that ended); 64 bytes for each validator a process met (`Split.voter`: its address, the stake delegated to it in
the epoch that ended and in the new one, what it keeps, and where it is among all the validators); and the rows
(`Split.rowAt`) and their hashes (`Split.hashAt`), each process's from where its share's first stake account
would be. A process says it is through a phase by writing a byte down a pipe of its own; this process says to go
on by a byte down another (and to stop by closing it). A process that ends before it is through closes its pipe
with it, and this one then reads its end: the turn is then worked out here, as `turn` does, and the same. -/

/-- The memory `turnSplit`'s processes share, and how it is laid out (see above). -/
structure Split where
  base : UInt64
  size : UInt64
  workers : UInt64
  /-- how many stake accounts there are -/
  count : UInt64

/-- The most processes `turnSplit` starts (it keeps two pipes a process open). -/
def splitMost : Nat := 64

/-- Where share `i`'s stake accounts begin among them all. -/
def Split.lo (s : Split) (i : UInt64) : UInt64 := if s.workers == 0 then 0 else i * s.count / s.workers

/-- Process `i`'s sums: [0] the cluster's effective, [8] activating, [16] deactivating stake in the epoch that
ended as far as its share goes; [24] how many validators it met, [32] the sum of its stake rewards, [40] how many
rows, [48] how many of its stake accounts are delegated; [56] with a stakes cache, how many of them a block not
yet final gave (high 32 bits) and how many were read from the world (low 32: `stakeAt`'s counts, which it keeps
in its own copy of the cache's memory). -/
def Split.ctl (s : Split) (i : UInt64) : UInt64 := s.base + 64 * i

/-- What this process sends: [0], [8], [16] the three sums; from [64], 48 bytes a validator. -/
def Split.glob (s : Split) : UInt64 := s.base + 64 * s.workers

/-- Validator `g` among them all, as this process sends it: [0] 1 if admitted, [8] its commission, [16] [24]
[32] its last entry of credits, [40] the stake delegated to it in the epoch that ended. -/
def Split.validator (s : Split) (g : UInt64) : UInt64 := s.glob + 64 + 48 * g

/-- Validator `j` that process `i` met: [0] its address, [32] the stake delegated to it in the epoch that ended
and [40] in the new one, as far as the share goes, [48] what it keeps of the share's rewards, [56] where it is
among all the validators (`Split.validator`). -/
def Split.voter (s : Split) (i j : UInt64) : UInt64 := s.glob + 64 + 48 * s.count + 64 * (s.lo i + j)

/-- Where process `i`'s rows and their hashes go. -/
def Split.rowAt (s : Split) (i : UInt64) : UInt64 := s.glob + 64 + 112 * s.count + 56 * s.lo i
def Split.hashAt (s : Split) (i : UInt64) : UInt64 := s.glob + 64 + 168 * s.count + 8 * s.lo i

/-- How many bytes the memory of `workers` processes and `count` stake accounts needs, in whole pages. -/
def Split.bytesFor (workers count : Nat) : UInt64 :=
  ((64 * workers.toUInt64 + 64 + 176 * count.toUInt64) + 4095) / 4096 * 4096

/-- Writes one byte down a pipe; false if it cannot. -/
def pipeSay (fd : UInt64) : IO Bool := do
  let b := Sys.scratch 8
  let p := Unsafe.addr b + 24
  Mem.store8 p 1
  for _ in [0:1000] do
    let r ← Sys.syscall 1 fd p 1 0 0 0
    if r == 1 then
      return true
    if !(Sys.isErr r && Sys.errno r == 4) then
      return false
  return false

/-- Reads one byte from a pipe, waiting for it; false at its end (no process left that may write to it). -/
def pipeHear (fd : UInt64) : IO Bool := do
  let b := Sys.scratch 8
  let p := Unsafe.addr b + 24
  repeat
    let r ← Sys.syscall 0 fd p 1 0 0 0
    if r == 1 then
      return true
    if !(Sys.isErr r && Sys.errno r == 4) then
      return false
  return false

/-- `n` bytes of the shared memory at `at_`, as an array. -/
def bytesOf (at_ : UInt64) (n : Nat) : IO ByteArray := do
  let buf := Sys.scratch n
  Mem.copy (Unsafe.addr buf + 24) at_ n.toUInt64
  Sys.setSize buf n.toUInt64

/-- Copies `b` into the shared memory at `at_`. -/
def bytesTo (at_ : UInt64) (b : ByteArray) : IO Unit :=
  Mem.copy at_ (Unsafe.addr b + 24) b.size.toUInt64

/-- The first epoch stake warms up and cools down at 9% of the cluster's effective stake, not 25% (`Epoch.rate`):
the epoch of the slot the feature's account says it was turned on at (Agave's `new_warmup_cooldown_rate_epoch`).
A cluster without that account, or where it is not on, is taken to have had it from the start, as this client
takes every feature mainnet has on (`Features`). -/
def warmupFrom (w : World) (m : Snapshot.Manifest) : IO UInt64 := do
  match Features.activatedAt (← w.get Features.warmupKey) with
  | some s => return (scheduleOf m).epochOf s
  | none => return 0

/-- What process `me` of `turnSplit`'s does with its share of the stake accounts `keys` (see above): `go` is the
pipe it is told to go on by, `done` the one it says it is through a phase by. It ends when told to stop, or when
this process is gone. -/
def splitWork (s : Split) (me : UInt64) (go done : UInt64) (world : World) (machine : Sbpf.Machine) (keys : ByteArray)
    (epoch : UInt64) (oldHistory blockhash : ByteArray) (rateFrom : UInt64) (sc : UInt64) : IO Unit := do
  let ended := epoch - 1
  -- (no further than the stake accounts go: the `min` changes nothing, and tells the prover so)
  let lo := min (s.lo me).toNat (keys.size / 32)
  let hi := min (s.lo (me + 1)).toNat (keys.size / 32)
  -- ---- A: the stake accounts, their delegations and their stake in the epoch that ended (as `turnCached`, each
  -- as numbers in `flat`)
  let (marks, voteBits, voteWords, marksLen) ← turnMarks sc world
  let mut flat := ByteArray.emptyWithCapacity (8 * turnFlat * (hi - lo).toUInt64).toNat
  let mut entries : UInt64 := 0
  let mut hits : UInt64 := 0
  let mut voters : Array Sbpf.Account := Array.emptyWithCapacity 1024
  let mut voterSlots : Array UInt64 := Array.replicate 65536 0
  let mut before : Array UInt64 := Array.emptyWithCapacity 1024
  let mut effective : UInt64 := 0
  let mut activating : UInt64 := 0
  let mut deactivating : UInt64 := 0
  for k in [lo:hi] do
    let mut found := false
    let mut stake : UInt64 := 0
    let mut activation : UInt64 := 0
    let mut deactivation : UInt64 := 0
    let mut credits : UInt64 := 0
    let mut lamports : UInt64 := 0
    let mut size : UInt64 := 0
    let mut voterAt_ : UInt64 := 0
    let mut voterKey := ByteArray.empty
    -- (with no cache, nothing here touches memory by address: official Lean's interpreter runs this path too)
    let p ← if marks != 0 then StakesCache.findStakeAt sc (Unsafe.addr keys + 24 + 32 * k.toUInt64) else pure StakesCache.notFound
    let mut inPlace := false
    if p != StakesCache.notFound then
      inPlace := !(← markedBit marks p)
    if inPlace then
      hits := hits + 1
      let r ← StakesCache.stakeRecordAt sc p
      let w ← Mem.load64 (r + 104)
      if w >>> 32 == 2 then
        found := true
        stake ← Mem.load64 (r + 64)
        activation ← Mem.load64 (r + 72)
        deactivation ← Mem.load64 (r + 80)
        credits ← Mem.load64 (r + 88)
        lamports ← Mem.load64 (r + 96)
        size := w &&& 0xFFFFFFFF
        voterAt_ := r + 32
    else
      let got ← stakeAt sc world (keys.extract (32 * k) (32 * k + 32))
      match got with
      | none => pure ()
      | some found_ =>
        let (d, l, sz) := found_
        found := true
        stake := d.stake
        activation := d.activation
        deactivation := d.deactivation
        credits := d.credits
        lamports := l
        size := sz.toUInt64
        voterKey := d.voter
    if found then
      let (e, warming, cooling) := Epoch.statusOf stake activation deactivation ended oldHistory rateFrom
      effective := Alpenglow.saturating effective e
      activating := Alpenglow.saturating activating warming
      deactivating := Alpenglow.saturating deactivating cooling
      let q ← if marks == 0 then pure StakesCache.notFound
        else if voterAt_ != 0 then StakesCache.findVoteAt sc voterAt_ else StakesCache.findVote sc voterKey
      let mut byRecord := false
      if q != StakesCache.notFound then
        byRecord := !(← markedBit (marks + voteBits) q)
      let mut v := Sbpf.notFound
      if byRecord then
        let w ← Mem.load64 (marks + voteWords + 8 * q)
        if w != 0 then
          v := (w - 1).toNat
      else
        if voterAt_ != 0 then
          voterKey ← bytesOf voterAt_ 32
        v := Sbpf.accountAt voterSlots voters voterKey
      if v == Sbpf.notFound then
        if voterAt_ != 0 && voterKey.size == 0 then
          voterKey ← bytesOf voterAt_ 32
        v := voters.size
        if byRecord then
          Mem.store64 (marks + voteWords + 8 * q) (v.toUInt64 + 1)
        else
          voterSlots := Sbpf.accountLinkGrowing voterSlots voters voterKey
        voters := voters.push (absent voterKey)
        before := before.push 0
      if h : v < before.size then
        before := before.set v (before[v] + e)
      let active : UInt64 := if e != 0 || warming != 0 then 1 else 0
      flat := Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64
        (Wire.putU64 flat k.toUInt64) stake) activation) deactivation) credits) lamports)
        (machine.rentMinimum (size &&& 0xFFFFFFFF).toNat)) e) (v.toUInt64 ||| (active <<< 32))
      entries := entries + 1
  if marks != 0 then
    Sys.unmap marks marksLen
    StakesCache.add sc StakesCache.cHits hits
  let ctl := s.ctl me
  Mem.store64 ctl effective
  Mem.store64 (ctl + 8) activating
  Mem.store64 (ctl + 16) deactivating
  Mem.store64 (ctl + 24) voters.size.toUInt64
  Mem.store64 (ctl + 48) entries
  if sc != 0 then
    Mem.store64 (ctl + 56) (((← StakesCache.counter sc StakesCache.cAbove) <<< 32) ||| ((← StakesCache.counter sc StakesCache.cFallback) &&& 0xFFFFFFFF))
  for h : j in [0:voters.size] do
    bytesTo (s.voter me j.toUInt64) (voters[j]'h.upper).key
    Mem.store64 (s.voter me j.toUInt64 + 32) (if h2 : j < before.size then before[j] else 0)
  if !(← pipeSay done) || !(← pipeHear go) then
    return
  -- ---- B: the stake of each in the new epoch, by the history with the epoch that ended
  let history := Epoch.historyWith oldHistory ended (← Mem.load64 s.glob) (← Mem.load64 (s.glob + 8)) (← Mem.load64 (s.glob + 16))
  let mut after : Array UInt64 := Array.replicate voters.size 0
  let mut n : UInt64 := 0
  while n < entries do
    let o := 8 * turnFlat * n
    n := n + 1
    let v := (Wire.u64 flat (o + 64).toNat &&& 0xFFFFFFFF).toNat
    if h : v < after.size then
      let (e, _, _) := Epoch.statusOf (Wire.u64 flat (o + 8).toNat) (Wire.u64 flat (o + 16).toNat) (Wire.u64 flat (o + 24).toNat) epoch history rateFrom
      after := after.set v (after[v] + e)
  for h : j in [0:after.size] do
    Mem.store64 (s.voter me j.toUInt64 + 40) (after[j]'h.upper)
  if !(← pipeSay done) || !(← pipeHear go) then
    return
  -- ---- C: each reward, with its validator's terms and stake (where it is among all, as this process says)
  let mut terms : Array UInt64 := Array.emptyWithCapacity (6 * voters.size)
  for j in [0:voters.size] do
    let at_ := s.validator (← Mem.load64 (s.voter me j.toUInt64 + 56))
    for i in [0:6] do
      terms := terms.push (← Mem.load64 (at_ + 8 * i.toUInt64))
  let inert := Features.has machine.features Features.inertStakes
  let mut rows := ByteArray.emptyWithCapacity (56 * entries).toNat
  let mut hashes := ByteArray.emptyWithCapacity (8 * entries).toNat
  let mut stakeRewards : UInt64 := 0
  let mut kept : Array UInt64 := Array.replicate voters.size 0
  let mut m : UInt64 := 0
  while m < entries do
    let o := 8 * turnFlat * m
    m := m + 1
    let last := Wire.u64 flat (o + 64).toNat
    let v := (last &&& 0xFFFFFFFF).toNat
    if h : 6 * v + 5 < terms.size ∧ v < kept.size then
      let r := Epoch.rewardOf (Wire.u64 flat (o + 8).toNat) (Wire.u64 flat (o + 16).toNat) (Wire.u64 flat (o + 32).toNat) ended
        (Wire.u64 flat (o + 56).toNat) (last >>> 32 != 0) (Wire.u64 flat (o + 40).toNat) (Wire.u64 flat (o + 48).toNat) (terms[6 * v]'(by omega) != 0)
        (terms[6 * v + 2]'(by omega)) (terms[6 * v + 3]'(by omega)) (terms[6 * v + 4]'(by omega)) (terms[6 * v + 5]'(by omega))
        (terms[6 * v + 1]'(by omega)) inert
      if r.due then
        let k := Wire.u64 flat o.toNat
        rows := Wire.putU64 (Wire.putU64 (Wire.putU64 (keys.copySlice (32 * k).toNat rows rows.size 32) r.staker) r.stake) r.credits
        hashes := Wire.putU64 hashes (Epoch.partitionHashAt blockhash keys (32 * k).toNat)
        stakeRewards := stakeRewards + r.staker
        kept := kept.set v (kept[v]'h.2 + r.commission) h.2
  bytesTo (s.rowAt me) rows
  bytesTo (s.hashAt me) hashes
  Mem.store64 (ctl + 32) stakeRewards
  Mem.store64 (ctl + 40) (rows.size / 56).toUInt64
  for h : j in [0:kept.size] do
    Mem.store64 (s.voter me j.toUInt64 + 48) (kept[j]'h.upper)
  if !(← pipeSay done) then
    return
  -- (and waits to be told to stop, so that it never ends before the others are through: one whose parent
  -- ended would end with it)
  let _ ← pipeHear go

/-- What `turnSplit` returns when it cannot work out the turn (the reason is beside it). -/
def turnNone : Array Sbpf.Account × UInt64 × ByteArray × Array UInt64 × Snapshot.EpochStakes :=
  (Array.emptyWithCapacity 0, 0, ByteArray.empty, Array.emptyWithCapacity 0, ⟨0, 0, Array.emptyWithCapacity 0⟩)

/-- Closes every descriptor of `fds`. -/
def closeAll (fds : Array UInt64) : IO Unit := do
  for fd in fds do
    Sys.close fd

/-- Descriptor `i` of `fds` (`turnSplit`'s pipes: [4j] and [4j+1] process j's go, read and write ends, [4j+2] and
[4j+3] its done). -/
def fdOf (fds : Array UInt64) (i : Nat) : UInt64 := if h : i < fds.size then fds[i] else 0xFFFFFFFF

/-- Whether each of `k` processes has said it is through the phase (in order); false if one ended first. -/
def splitThrough (fds : Array UInt64) (k : Nat) : IO Bool := do
  for j in [0:k] do
    if !(← pipeHear (fdOf fds (4 * j + 2))) then
      return false
  return true

/-- Tells each of `k` processes to go on. -/
def splitGoOn (fds : Array UInt64) (k : Nat) : IO Unit := do
  for j in [0:k] do
    let _ ← pipeSay (fdOf fds (4 * j + 1))

/-- `turnSplit` gives up, saying `why`: the first process (`pid`) killed and waited for (the others end with it),
the descriptors this process kept (`mine`) closed, the memory let go. -/
def splitGiveUp (pid : UInt64) (mine : Array UInt64) (base size : UInt64) (why : String)
    : IO (String × Array Sbpf.Account × UInt64 × ByteArray × Array UInt64 × Snapshot.EpochStakes) := do
  if !(Sys.isErr pid) then
    Sys.kill pid 9
    while Sys.errno (← Sys.syscall 61 pid 0 0 0 0 0) == 4 do
      pure ()
  closeAll mine
  Sys.unmap base size
  return (why, turnNone)

/-- `turn`, worked out by `workers` processes (see above). Returns "" and what `turn` returns; or why it could not
(nothing is left of it then: `turn` works it out instead). -/
def turnSplit (workers : Nat) (timing : Bool) (slot : UInt64) (world : World) (machine : Sbpf.Machine) (manifest : Snapshot.Manifest)
    (keys : ByteArray) (epoch supply height : UInt64) (blockhash : ByteArray) (perBlock fee : UInt64) (sc : UInt64)
    : IO (String × Array Sbpf.Account × UInt64 × ByteArray × Array UInt64 × Snapshot.EpochStakes) := do
  let started ← Sys.monoMs
  let ended := epoch - 1
  let count := keys.size / 32
  let k := min workers splitMost
  let oldHistory ← world.get Sbpf.stakeHistorySysvar
  let rateFrom ← warmupFrom world manifest
  -- ---- the memory, and two pipes a process: [4i] and [4i+1] go (read, write), [4i+2] and [4i+3] done
  let size := Split.bytesFor k count
  -- (mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0): pages made as they are written)
  let base ← Sys.syscall 9 0 size 3 0x21 0xFFFFFFFFFFFFFFFF 0
  if Sys.isErr base then
    return (s!"no shared memory ({size} bytes): error {Sys.errno base}", turnNone)
  let s : Split := ⟨base, size, k.toUInt64, count.toUInt64⟩
  let mut fds : Array UInt64 := Array.emptyWithCapacity (4 * k)
  for _ in [0:2 * k] do
    let two := Sys.scratch 8
    let r ← Sys.syscall 22 (Unsafe.addr two + 24) 0 0 0 0 0
    if Sys.isErr r then
      closeAll fds
      Sys.unmap base size
      return (s!"no pipe: error {Sys.errno r}", turnNone)
    fds := fds.push (← Mem.load32 (Unsafe.addr two + 24))
    fds := fds.push (← Mem.load32 (Unsafe.addr two + 28))
  -- ---- the processes: this one starts the first, and each started starts others, i + 2^j for each 2^j > i,
  -- so that they are all started after as many forks one after another as it takes to double to `k`: a fork
  -- copies the page tables of all the memory this process holds
  let me ← Sys.getpid
  let pid ← Sys.fork
  if pid == 0 then
    Sys.dieWithParent
    if !(← parentIs me) then
      Sys.exit 0
    let mut i : UInt64 := 0
    let mut step : UInt64 := 1
    while i + step < k.toUInt64 do
      let parent ← Sys.getpid
      let child ← Sys.fork
      if child == 0 then
        Sys.dieWithParent
        if !(← parentIs parent) then
          Sys.exit 0
        i := i + step
      step := 2 * step
    -- (each keeps only its own ends: its go to read, its done to write; so that one that ends closes its done)
    let me := min i.toNat k
    for j in [0:k] do
      Sys.close (fdOf fds (4 * j + 1))
      Sys.close (fdOf fds (4 * j + 2))
      if j != me then
        Sys.close (fdOf fds (4 * j))
        Sys.close (fdOf fds (4 * j + 3))
    splitWork s i (fdOf fds (4 * me)) (fdOf fds (4 * me + 3)) world machine keys epoch oldHistory.data blockhash rateFrom sc
    Sys.exit 0
  -- (this process keeps the write ends of go, and their read ends too: then a write to one whose process has
  -- ended is no error; and the read ends of done)
  for j in [0:k] do
    Sys.close (fdOf fds (4 * j + 3))
  let mut mine : Array UInt64 := Array.emptyWithCapacity (3 * k)
  for j in [0:k] do
    mine := mine.push (fdOf fds (4 * j))
    mine := mine.push (fdOf fds (4 * j + 1))
    mine := mine.push (fdOf fds (4 * j + 2))
  if Sys.isErr pid then
    return ← splitGiveUp pid mine base size s!"no process: error {Sys.errno pid}"
  let forked ← Sys.monoMs
  -- ---- A, then the validators in the order met, and the sums
  if !(← splitThrough fds k) then
    return ← splitGiveUp pid mine base size "a process ended in phase A"
  let doneA ← Sys.monoMs
  let mut validators : Array Sbpf.Account := Array.emptyWithCapacity 8192
  let mut validatorSlots : Array UInt64 := Array.replicate 262144 0
  let mut effective : UInt64 := 0
  let mut activating : UInt64 := 0
  let mut deactivating : UInt64 := 0
  let mut staked : UInt64 := 0
  for i in [0:k] do
    let ctl := s.ctl i.toUInt64
    effective := Alpenglow.saturating effective (← Mem.load64 ctl)
    activating := Alpenglow.saturating activating (← Mem.load64 (ctl + 8))
    deactivating := Alpenglow.saturating deactivating (← Mem.load64 (ctl + 16))
    staked := staked + (← Mem.load64 (ctl + 48))
    if sc != 0 then
      let w ← Mem.load64 (ctl + 56)
      StakesCache.add sc StakesCache.cAbove (w >>> 32)
      StakesCache.add sc StakesCache.cFallback (w &&& 0xFFFFFFFF)
    -- (how many validators a process met: no more than the stake accounts, the `min` tells the prover)
    let met := min (← Mem.load64 (ctl + 24)).toNat count
    for j in [0:met] do
      let key ← bytesOf (s.voter i.toUInt64 j.toUInt64) 32
      let mut g := Sbpf.accountAt validatorSlots validators key
      if g == Sbpf.notFound then
        g := validators.size
        validatorSlots := Sbpf.accountLinkGrowing validatorSlots validators key
        validators := validators.push (← voterAt sc world key)
      Mem.store64 (s.voter i.toUInt64 j.toUInt64 + 56) g.toUInt64
  -- (the stake accounts the cache gave the processes: those neither a block not yet final gave nor read)
  if sc != 0 then
    let other := (← StakesCache.counter sc StakesCache.cAbove) + (← StakesCache.counter sc StakesCache.cFallback)
    StakesCache.add sc StakesCache.cHits (count.toUInt64 - other)
  let history := Epoch.historyWith oldHistory.data ended effective activating deactivating
  let mut before : Vector UInt64 validators.size := Vector.replicate validators.size 0
  for i in [0:k] do
    let met := min (← Mem.load64 (s.ctl i.toUInt64 + 24)).toNat count
    for j in [0:met] do
      let g := (← Mem.load64 (s.voter i.toUInt64 j.toUInt64 + 56)).toNat
      if h : g < validators.size then
        before := before.set g (before[g] + (← Mem.load64 (s.voter i.toUInt64 j.toUInt64 + 32)))
  Mem.store64 s.glob effective
  Mem.store64 (s.glob + 8) activating
  Mem.store64 (s.glob + 16) deactivating
  splitGoOn fds k
  -- ---- B, then the validators admitted
  if !(← splitThrough fds k) then
    return ← splitGiveUp pid mine base size "a process ended in phase B"
  let doneB ← Sys.monoMs
  let mut after : Vector UInt64 validators.size := Vector.replicate validators.size 0
  for i in [0:k] do
    let met := min (← Mem.load64 (s.ctl i.toUInt64 + 24)).toNat count
    for j in [0:met] do
      let g := (← Mem.load64 (s.voter i.toUInt64 j.toUInt64 + 56)).toNat
      if h : g < validators.size then
        after := after.set g (after[g] + (← Mem.load64 (s.voter i.toUInt64 j.toUInt64 + 40)))
  let (admitted, isAdmitted, terms) := admission machine manifest ended epoch fee validators after
  for h : g in [0:validators.size] do
    have : g < validators.size := h.upper
    let at_ := s.validator g.toUInt64
    Mem.store64 at_ (if isAdmitted[g] then 1 else 0)
    for h2 : i in [0:4] do
      have : i < 4 := h2.upper
      Mem.store64 (at_ + 8 + 8 * i.toUInt64) (terms[4 * g + i]'(by omega))
    Mem.store64 (at_ + 40) before[g]
  splitGoOn fds k
  -- ---- C, then the rows, one share after another, and what each validator keeps
  if !(← splitThrough fds k) then
    return ← splitGiveUp pid mine base size "a process ended in phase C"
  let doneC ← Sys.monoMs
  -- (each process's rows: no more than its stake accounts; all of them, no more than all the stake accounts)
  let mut sum : UInt64 := 0
  for i in [0:k] do
    sum := sum + (← Mem.load64 (s.ctl i.toUInt64 + 40))
  if sum > count.toUInt64 then
    return ← splitGiveUp pid mine base size s!"{sum} rows from {count} stake accounts"
  let total := min sum.toNat count
  let rowsBuf := Sys.scratch (56 * total)
  let hashesBuf := Sys.scratch (8 * total)
  let mut at_ : UInt64 := 0
  let mut stakeRewards : UInt64 := 0
  let mut kept : Vector UInt64 validators.size := Vector.replicate validators.size 0
  for i in [0:k] do
    let n ← Mem.load64 (s.ctl i.toUInt64 + 40)
    Mem.copy (Unsafe.addr rowsBuf + 24 + 56 * at_) (s.rowAt i.toUInt64) (56 * n)
    Mem.copy (Unsafe.addr hashesBuf + 24 + 8 * at_) (s.hashAt i.toUInt64) (8 * n)
    at_ := at_ + n
    stakeRewards := stakeRewards + (← Mem.load64 (s.ctl i.toUInt64 + 32))
    let met := min (← Mem.load64 (s.ctl i.toUInt64 + 24)).toNat count
    for j in [0:met] do
      let g := (← Mem.load64 (s.voter i.toUInt64 j.toUInt64 + 56)).toNat
      if h : g < validators.size then
        kept := kept.set g (kept[g] + (← Mem.load64 (s.voter i.toUInt64 j.toUInt64 + 48)))
  let rows ← Sys.setSize rowsBuf (56 * total).toUInt64
  let hashes ← Sys.setSize hashesBuf (8 * total).toUInt64
  -- (the processes told to stop; the first waited for: the others end with it, or on their own)
  closeAll mine
  while Sys.errno (← Sys.syscall 61 pid 0 0 0 0 0) == 4 do
    pure ()
  Sys.unmap base size
  let back ← Sys.monoMs
  let out ← turnClose world machine manifest epoch supply height blockhash perBlock fee oldHistory history validators before after kept
    admitted rows hashes stakeRewards staked.toNat
  if timing then
    IO.println s!"timing: slot {slot}: epoch turn in {k} processes: started in {forked - started} ms; stake accounts read, their delegations and stake {doneA - forked} ms; stake in the new epoch {doneB - doneA} ms; rewards {doneC - doneB} ms; rows back, processes ended {back - doneC} ms; grouped by block and the rest {(← Sys.monoMs) - back} ms{← stakesLine sc}"
  return ("", out)

/-- What the first block of `epoch` does before its transactions (`Solana.Epoch` has the arithmetic).
`keys` are the addresses of all stake accounts that may be delegated, `supply` and `height` the lamports
in existence and the number of blocks before this one, `blockhash` the parent block's. Returns the
accounts as it leaves them; the supply; the stake rewards that the following blocks pay (56 bytes each:
the stake account, its reward, and the stake and credits it then has), grouped by block, and where each
block's begin; and the stakes of the epoch after this one.

With `workers` (`--reward-workers`), that many processes work it out (`turnSplit`), to the same result; else, or
if they cannot, this one does, one stake account after another. With `timing`, it says where the time went.
With a stakes cache (`sc` not 0, `--stakes-cache`), the stake accounts and their validators' come from it
(`stakeAt`, `voterAt`), and none is read ahead; else from the world, with `readers` processes reading ahead. -/
def turnCached (sc : UInt64) (workers : Nat) (timing : Bool) (slot : UInt64) (world : World) (machine : Sbpf.Machine) (manifest : Snapshot.Manifest)
    (keys : ByteArray) (epoch supply height : UInt64) (blockhash : ByteArray) (perBlock fee : UInt64)
    : IO (Array Sbpf.Account × UInt64 × ByteArray × Array UInt64 × Snapshot.EpochStakes) := do
  if sc != 0 then
    StakesCache.restart sc
  if workers != 0 then
    let (why, out) ← turnSplit workers timing slot world machine manifest keys epoch supply height blockhash perBlock fee sc
    if why == "" then
      return out
    IO.println s!"slot {slot}: epoch {epoch}: its stake rewards could not be worked out in {workers} processes ({why}): worked out here instead"
  -- (the clock is read only with `timing`: `Sys.nowUs` exists as machine code only, not to the official interpreter)
  let started ← if timing then Sys.monoMs else pure 0
  let ended := epoch - 1
  let oldHistory ← world.get Sbpf.stakeHistorySysvar
  let rateFrom ← warmupFrom world manifest
  -- ---- every delegated stake account, and the validators they are delegated to, as each is first met: each
  -- stake account as numbers, `turnFlat` of them in `flat` (`turnEntry`), with no object of its own
  let count := keys.size / 32
  let (marks, voteBits, voteWords, marksLen) ← turnMarks sc world
  let mut flat := ByteArray.emptyWithCapacity (8 * turnFlat * count.toUInt64).toNat
  let mut entries : UInt64 := 0
  let mut hits : UInt64 := 0
  let mut validators : Array Sbpf.Account := Array.emptyWithCapacity 8192
  let mut validatorSlots : Array UInt64 := Array.replicate 262144 0
  let mut effective : UInt64 := 0
  let mut activating : UInt64 := 0
  let mut deactivating : UInt64 := 0
  -- (with a stakes cache, nothing to read ahead: the stake accounts are in memory)
  let reading ← if sc != 0 then pure (Array.emptyWithCapacity 0 : Array UInt64) else readAhead world keys
  for k in [0:count] do
    -- its numbers from the cache's record, where it has one that no block not yet final changes; else `stakeAt`
    let mut found := false
    let mut stake : UInt64 := 0
    let mut activation : UInt64 := 0
    let mut deactivation : UInt64 := 0
    let mut credits : UInt64 := 0
    let mut lamports : UInt64 := 0
    let mut size : UInt64 := 0
    let mut voterAt_ : UInt64 := 0
    let mut voterKey := ByteArray.empty
    -- (with no cache, nothing here touches memory by address: official Lean's interpreter runs this path too)
    let p ← if marks != 0 then StakesCache.findStakeAt sc (Unsafe.addr keys + 24 + 32 * k.toUInt64) else pure StakesCache.notFound
    let mut inPlace := false
    if p != StakesCache.notFound then
      inPlace := !(← markedBit marks p)
    if inPlace then
      hits := hits + 1
      let r ← StakesCache.stakeRecordAt sc p
      let w ← Mem.load64 (r + 104)
      if w >>> 32 == 2 then
        found := true
        stake ← Mem.load64 (r + 64)
        activation ← Mem.load64 (r + 72)
        deactivation ← Mem.load64 (r + 80)
        credits ← Mem.load64 (r + 88)
        lamports ← Mem.load64 (r + 96)
        size := w &&& 0xFFFFFFFF
        voterAt_ := r + 32
    else
      let got ← stakeAt sc world (keys.extract (32 * k) (32 * k + 32))
      match got with
      | none => pure ()
      | some found_ =>
        let (d, l, sz) := found_
        found := true
        stake := d.stake
        activation := d.activation
        deactivation := d.deactivation
        credits := d.credits
        lamports := l
        size := sz.toUInt64
        voterKey := d.voter
    if found then
      let (e, warming, cooling) := Epoch.statusOf stake activation deactivation ended oldHistory.data rateFrom
      effective := Alpenglow.saturating effective e
      activating := Alpenglow.saturating activating warming
      deactivating := Alpenglow.saturating deactivating cooling
      -- its validator: by the cache's vote record where it has one no block not yet final changes; else by address
      let q ← if marks == 0 then pure StakesCache.notFound
        else if voterAt_ != 0 then StakesCache.findVoteAt sc voterAt_ else StakesCache.findVote sc voterKey
      let mut byRecord := false
      if q != StakesCache.notFound then
        byRecord := !(← markedBit (marks + voteBits) q)
      let mut v := Sbpf.notFound
      if byRecord then
        let w ← Mem.load64 (marks + voteWords + 8 * q)
        if w != 0 then
          v := (w - 1).toNat
      else
        if voterAt_ != 0 then
          voterKey ← bytesOf voterAt_ 32
        v := Sbpf.accountAt validatorSlots validators voterKey
      if v == Sbpf.notFound then
        if voterAt_ != 0 && voterKey.size == 0 then
          voterKey ← bytesOf voterAt_ 32
        v := validators.size
        if byRecord then
          Mem.store64 (marks + voteWords + 8 * q) (v.toUInt64 + 1)
        else
          validatorSlots := Sbpf.accountLink validatorSlots validators voterKey v
        validators := validators.push (← voterAt sc world voterKey)
      let active : UInt64 := if e != 0 || warming != 0 then 1 else 0
      flat := Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64
        (Wire.putU64 flat k.toUInt64) stake) activation) deactivation) credits) lamports)
        (machine.rentMinimum (size &&& 0xFFFFFFFF).toNat)) e) (v.toUInt64 ||| (active <<< 32))
      entries := entries + 1
  stopReading reading
  if marks != 0 then
    Sys.unmap marks marksLen
    StakesCache.add sc StakesCache.cHits hits
  let doneA ← if timing then Sys.monoMs else pure 0
  -- the history gains the epoch that ended, and with it each validator's stake in the new epoch is known:
  -- the stake delegated to each validator in the epoch that ended, and in the new one
  let history := Epoch.historyWith oldHistory.data ended effective activating deactivating
  let mut before : Vector UInt64 validators.size := Vector.replicate validators.size 0
  let mut after : Vector UInt64 validators.size := Vector.replicate validators.size 0
  let mut i : UInt64 := 0
  while i < entries do
    let o := 8 * turnFlat * i
    i := i + 1
    let v := (Wire.u64 flat (o + 64).toNat &&& 0xFFFFFFFF).toNat
    if h : v < validators.size then
      let (e, _, _) := Epoch.statusOf (Wire.u64 flat (o + 8).toNat) (Wire.u64 flat (o + 16).toNat) (Wire.u64 flat (o + 24).toNat) epoch history rateFrom
      before := before.set v (before[v] + Wire.u64 flat (o + 56).toNat)
      after := after.set v (after[v] + e)
  let doneB ← if timing then Sys.monoMs else pure 0
  -- ---- the validators admitted to the epoch after this one, and every stake account's reward, and what its
  -- validator keeps of it
  let (admitted, isAdmitted, terms) := admission machine manifest ended epoch fee validators after
  let mut rows := ByteArray.emptyWithCapacity (56 * entries).toNat
  let mut stakeRewards : UInt64 := 0
  let mut kept : Vector UInt64 validators.size := Vector.replicate validators.size 0
  let inert := Features.has machine.features Features.inertStakes
  let mut m : UInt64 := 0
  while m < entries do
    let o := 8 * turnFlat * m
    m := m + 1
    let last := Wire.u64 flat (o + 64).toNat
    let v := (last &&& 0xFFFFFFFF).toNat
    if h : v < validators.size then
      let r := Epoch.rewardOf (Wire.u64 flat (o + 8).toNat) (Wire.u64 flat (o + 16).toNat) (Wire.u64 flat (o + 32).toNat) ended
        (Wire.u64 flat (o + 56).toNat) (last >>> 32 != 0) (Wire.u64 flat (o + 40).toNat) (Wire.u64 flat (o + 48).toNat) isAdmitted[v]
        (terms[4 * v + 1]'(by omega)) (terms[4 * v + 2]'(by omega)) (terms[4 * v + 3]'(by omega)) before[v] (terms[4 * v]'(by omega))
        inert
      if r.due then
        let k := Wire.u64 flat o.toNat
        rows := Wire.putU64 (Wire.putU64 (Wire.putU64 (keys.copySlice (32 * k).toNat rows rows.size 32) r.staker) r.stake) r.credits
        stakeRewards := stakeRewards + r.staker
        kept := kept.set v (kept[v] + r.commission)
  let doneC ← if timing then Sys.monoMs else pure 0
  let out ← turnClose world machine manifest epoch supply height blockhash perBlock fee oldHistory history validators before after kept
    admitted rows ByteArray.empty stakeRewards entries.toNat
  if timing then
    IO.println s!"timing: slot {slot}: epoch turn here: stake accounts read, their delegations and stake {doneA - started} ms; stake in the new epoch {doneB - doneA} ms; rewards {doneC - doneB} ms; grouped by block and the rest {(← Sys.monoMs) - doneC} ms{← stakesLine sc}"
  return out

/-- `turnCached` with no stakes cache: the stake and vote accounts read from the world. -/
def turnWith (workers : Nat) (timing : Bool) (slot : UInt64) (world : World) (machine : Sbpf.Machine) (manifest : Snapshot.Manifest)
    (keys : ByteArray) (epoch supply height : UInt64) (blockhash : ByteArray) (perBlock fee : UInt64)
    : IO (Array Sbpf.Account × UInt64 × ByteArray × Array UInt64 × Snapshot.EpochStakes) :=
  turnCached 0 workers timing slot world machine manifest keys epoch supply height blockhash perBlock fee

/-- `turnWith`, worked out here (no processes of its own but `readAhead`'s), saying nothing of its time. -/
def turn (world : World) (machine : Sbpf.Machine) (manifest : Snapshot.Manifest) (keys : ByteArray) (epoch supply height : UInt64)
    (blockhash : ByteArray) (perBlock fee : UInt64) : IO (Array Sbpf.Account × UInt64 × ByteArray × Array UInt64 × Snapshot.EpochStakes) :=
  turnWith 0 false 0 world machine manifest keys epoch supply height blockhash perBlock fee

/-- Pays the stake rewards `rows[from_, to)` of the epoch `ended` (see `turn`): each stake account gains
its reward and takes on the stake and credits worked out for it, the stake no more than its balance can
back. Returns the accounts as it leaves them, among them the record of what has been paid, which `last`
closes; each of them as it found it, in the same order (so that the block need not read them again); and the
lamports created. -/
def pay (world : World) (machine : Sbpf.Machine) (rows : ByteArray) (from_ to : Nat) (ended : UInt64) (last : Bool)
    : IO (Array Sbpf.Account × Array Sbpf.Account × UInt64) := do
  -- (no further than the rows there are)
  let stop := min to (rows.size / 56)
  let mut writes : Array Sbpf.Account := Array.emptyWithCapacity (stop - from_ + 1)
  let mut found : Array Sbpf.Account := Array.emptyWithCapacity (stop - from_ + 1)
  let mut created : UInt64 := 0
  let mut owed : UInt64 := 0
  for k in [from_:stop] do
    let a ← world.get (rows.extract (56 * k) (56 * k + 32))
    let reward := Wire.u64 rows (56 * k + 32)
    owed := owed + reward
    -- (a stake account closed since the epoch ended has lost its reward; a delegated one is 200 bytes)
    if a.owner == Bank.stakeProgram && a.lamports != 0 && Epoch.delegated a.data && a.data.size >= 196 then
      let minimum := machine.rentMinimum a.data.size
      let backed := if a.lamports + reward < minimum then 0 else a.lamports + reward - minimum
      let stake := if Wire.u64 rows (56 * k + 40) < backed then Wire.u64 rows (56 * k + 40) else backed
      let mut data := Sbpf.storeAt (Sbpf.storeAt a.data 156 8 stake) 188 8 (Wire.u64 rows (56 * k + 48))
      if stake == 0 && Wire.u64 rows (56 * k + 40) != 0 then
        data := Sbpf.storeAt data 172 8 ended
      writes := writes.push { a with lamports := a.lamports + reward, data := data }
      found := found.push a
      created := created + reward
  -- (the record: what has been paid at 72, and whether payments go on at 80)
  let record ← world.get Sbpf.epochRewardsSysvar
  let mut data := if record.data.size >= 80 then Sbpf.storeAt record.data 72 8 (Wire.u64 record.data 72 + owed) else record.data
  if h : last ∧ data.size > 80 then
    data := data.set 80 0 h.right
  return (writes.push { record with data := data }, found.push record, created)

/-- What the block at `height` of `epoch` (not its first) pays of the stake rewards being paid (`owing`, grouped
by block as `owingFrom` says; see `turn`): its share (`pay`), from the height the EpochRewards sysvar records
on. Returns the accounts as it leaves them, the lamports created, and what is owed after it. A payout goes on
while `owingFrom` says it does, whether or not there are rewards: an epoch with none still pays over one block,
which ends it (and sets the sysvar inactive), as Agave's `distribute_partitioned_epoch_rewards` does. With the
accounts, each as it was found (`pay`). -/
def payShare (world : World) (machine : Sbpf.Machine) (owing : ByteArray) (owingFrom : Array UInt64) (height epoch : UInt64)
    : IO (Array Sbpf.Account × Array Sbpf.Account × UInt64 × ByteArray × Array UInt64) := do
  if owingFrom.size == 0 then
    return (Array.emptyWithCapacity 0, Array.emptyWithCapacity 0, 0, owing, owingFrom)
  let first := Wire.u64 (← world.get Sbpf.epochRewardsSysvar).data 0
  let share := (height - first).toNat
  if hs : height >= first ∧ share < owingFrom.size ∧ share + 1 < owingFrom.size then
    let last := share + 2 == owingFrom.size
    let (writes, found, created) ← pay world machine owing (owingFrom[share]'(by omega)).toNat (owingFrom[share + 1]'(by omega)).toNat (epoch - 1) last
    return (writes, found, created, (if last then ByteArray.empty else owing), (if last then Array.emptyWithCapacity 0 else owingFrom))
  return (Array.emptyWithCapacity 0, Array.emptyWithCapacity 0, 0, owing, owingFrom)

/-- The chain as of one block: what the bank carries from block to block, the accounts aside. Executing a
block (`step`) makes a new one from its parent's and changes nothing else, so that the chain of a block
not yet final can be dropped. Its accounts are those of the final world, under what each block since the
final one changed (`layers`). -/
structure Chain where
  slot : UInt64
  /-- the block's id (empty for the state a run starts from), and the slot and id of its parent -/
  id : ByteArray
  parent : UInt64
  parentId : ByteArray
  bankHash : ByteArray
  /-- the lattice hash of all accounts -/
  sum : Array UInt64
  /-- the block's blockhash; and the recent ones with it, newest last: a transaction must name one of the last 150 -/
  latest : ByteArray
  recent : ByteArray
  /-- the lamports in existence and the number of blocks so far -/
  supply : UInt64
  height : UInt64
  /-- the programs loaded, and the sysvars as of the block -/
  machine : Sbpf.Machine
  /-- the stakes of the epochs known (the snapshot's, and those worked out at each turn of an epoch since),
  and from them who leads each slot: its vote account, and who collects its fees -/
  manifest : Snapshot.Manifest
  leaderVotes : ByteArray
  leaderCollectors : ByteArray
  /-- the validators of `rankedEpoch` in the order certificates name them -/
  ranked : Array Snapshot.Voter
  rankedEpoch : UInt64
  /-- the stake rewards of the epoch that ended, while they are being paid (see `turn`) -/
  owing : ByteArray
  owingFrom : Array UInt64
  /-- what each block after the final one, up to this one, changed: the oldest first; none if this is final -/
  layers : Array Held
  /-- the status cache: of each of the last 151 blocks, oldest first, the transactions processed (charged, or
  no-ops: Agave's status cache holds every transaction committed, one with a durable nonce too), two words each as
  `Leader.keys` gives them -/
  processed : Array (Array UInt64)
  /-- what the bank registered with its blockhash (`FeeRate.derive`), and the signatures it processed: the
  next bank's number follows from both -/
  lamportsPerSignature : UInt64
  signatures : UInt64
  /-- with `--conflicts`: every account the block changed, as it was before it, linked in `changedSlots`
  (`Conflicts`); empty otherwise, and for the state a run starts from -/
  changedSlots : Array UInt64
  changed : Array Sbpf.Account

def epochOf (m : Snapshot.Manifest) (slot : UInt64) : UInt64 :=
  (scheduleOf m).epochOf slot

/-- The epoch whose leader schedule is known at `slot`, as the Clock sysvar records it (Agave's
`EpochSchedule::get_leader_schedule_epoch`): the next one in a warm-up epoch; after, the epoch of the slot
`leaderScheduleOffset` later. Mainnet's offset is an epoch's length, so it is always the next epoch there; a
genesis may set another. -/
def leaderEpochOf (m : Snapshot.Manifest) (slot : UInt64) : UInt64 :=
  if slot < m.firstNormalSlot then epochOf m slot + 1
  else if m.slotsPerEpoch == 0 then m.firstNormalEpoch
  else m.firstNormalEpoch + (slot - m.firstNormalSlot + m.leaderScheduleOffset) / m.slotsPerEpoch

/-- How many blocks of the small classes' free lists a `mem` line walks at most (`Alloc.line`): a few milliseconds. -/
def memWalk : UInt64 := 65536

/-- How often the `mem` lines come: about every minute. -/
def memEvery : UInt64 := 60000

/-- The `mem` lines: what this process's allocator holds (`Alloc.line`), and how big each thing kept from block to
block is: the accounts held (those with a lattice hash counted in one of every 64), the blocks not yet final below and
the accounts they changed, the account cache (as it counts itself, and its bound), the log's index (its entries, and the
memory of its table, and of the one before while it doubles), the stake accounts changed since the snapshot, the
blocks waiting, the chains executed ahead, the layers of the last final block, and the status cache. Each about every
minute (`memEvery`), with what working them out took; and each worker's, as it last wrote it (`Parallel.memLine`, each
half minute). -/
def memLines (world : World) (final : Chain) (waiting : Array Waiting) (tree : Array Chain) (workerFiles : Array String) : IO Unit := do
  let started ← Sys.nowUs
  let alloc ← Alloc.line memWalk
  let held := world.held
  let mut sampled : UInt64 := 0
  let mut hashed : UInt64 := 0
  for hk : k in [0:held.hashes.size] do
    if k % 64 == 0 then
      sampled := sampled + 1
      if (held.hashes[k]'hk.upper).size != 0 then
        hashed := hashed + 1
  let mut belowAccounts : UInt64 := 0
  for l in world.below do
    belowAccounts := belowAccounts + l.accounts.size.toUInt64
  let mut processed : UInt64 := 0
  for x in final.processed do
    processed := processed + x.size.toUInt64
  let (logEntries, logBytes) := if h : 0 < world.overlays.size then
      let o := world.overlays[0]
      (o.used.toUInt64, ((16 : UInt64) <<< o.bits.toUInt64) + (if o.old != 0 then (16 : UInt64) <<< o.oldBits.toUInt64 else 0))
    else (0, 0)
  let took := (← Sys.nowUs) - started
  IO.println s!"mem          main: {alloc} · {took} us"
  IO.println s!"mem          held {Fmt.thousands held.accounts.size.toUInt64} accounts ({if sampled == 0 then 0 else 100 * hashed / sampled}% with a lattice hash, by 1 in 64), {held.bytes / 1048576} MB of data; below {world.below.size} blocks, {Fmt.thousands belowAccounts} accounts; cache {Fmt.thousands world.cache.count} accounts, {world.cache.bytes / 1048576} MB counted of {world.cache.most / 1048576}; log index {Fmt.thousands logEntries} entries in {logBytes / 1048576} MB; stake keys {Fmt.thousands (world.stakeKeys.size / 32).toUInt64}; waiting {waiting.size}, tree {tree.size}, layers {final.layers.size}; status cache {final.processed.size} blocks, {Fmt.thousands processed} words"
  let lines ← Parallel.memLines workerFiles
  for hi : i in [0:lines.size] do
    IO.println s!"mem          worker {i}: {lines[i]'hi.upper}"
  let shared ← Parallel.sharedCodeLine started
  if shared != "" then
    IO.println s!"mem          {shared}"

/-- `--give-back off`, and the default: memory is never given back (`--give-back 8`, a reserve of 8 MiB in each of
the allocator's larger classes, is the one measured). -/
def giveBackOff : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- When `due`, and `reserve` is not `giveBackOff`: `Alloc.giveBack reserve`, said in a `mem` line if `say`. -/
def giveBackIf (due : Bool) (reserve : UInt64) (say : Bool) : IO Unit := do
  if due && reserve != giveBackOff then
    let line ← Alloc.giveBackLine reserve
    if say then
      IO.println s!"mem          {line}"

/-- What becomes of the file of the block of `slot` once a save has passed it (`--keep-blocks`): moved into `keep` if
that is not "" (where it stays for what keeps the run's blocks: a move, so that nothing is lost between the save and
a copy), else deleted. One that cannot be moved (none there, or `keep` on another file system) stays where it is. A
part not yet put together goes. -/
def dropBlock (blocksDir keep : String) (slot : UInt64) : IO Unit := do
  if keep != "" then
    -- (moved there; where a hard link to it is there already, the rename leaves both names, as rename(2) does
    -- for two names of one file, and the spool's is taken away. A block that could not be moved stays.)
    if ← Sys.rename s!"{blocksDir}/{slot}.block" s!"{keep}/{slot}.block" then
      Sys.unlink s!"{blocksDir}/{slot}.block"
  else
    Sys.unlink s!"{blocksDir}/{slot}.block"
  Sys.unlink s!"{blocksDir}/{slot}.part"

/-- Saves the state as of the final chain `c` for a later run to go on from: the changed accounts to the
log, then `bank.bin` beside it (a tag, the slot, the length of the log, the bank hash, the blockhash, the
lattice hash, the supply, the block height, the lamports a signature and the signatures, the recent blockhashes), which is what makes the log's new end
count; before it `stake-keys.bin`, the stake accounts met since the snapshot. (An epoch's turn leaves two
more files there: the stakes it worked out, and the rewards being paid.) The blocks executed since `from_`
are no longer needed (in `blocksDir`; "" for none to delete): they go (`dropBlock`: to `keep`, if that is not ""). This survives the process being killed at any moment. -/
def checkpoint (w : World) (dir blocksDir keep : String) (from_ : UInt64) (c : Chain) : IO World := do
  let saved ← w.save c.slot
  if h : saved.overlays.size = 0 then
    fail s!"cannot save the state in {dir}"
  else
    let log := saved.overlays[0]'(by omega)
    -- (each file on the disk, under its name, before the next: bank.bin last, which makes the others count;
    -- the disk refusing any of it stops the save before bank.bin is written)
    if !(← Sys.sync log.fd) then
      fail s!"cannot save the state in {dir}: the log of changes is not on the disk (fsync failed)"
    -- (stake-keys.bin is read back with every bank.bin: one not written stops the save before bank.bin is)
    if !(← Sys.writeFileDurable s!"{dir}/stake-keys.bin" dir saved.stakeKeys) then
      fail s!"cannot save the state in {dir}"
    -- (the status cache of the last 151 blocks, which a run that goes on from here starts with: named by the
    -- slot, so a stop before `bank.bin` is written never pairs one with a `bank.bin` of another slot)
    if !(← Sys.writeFileDurable s!"{dir}/processed-{c.slot}.bin" dir (StatusCache.save c.processed)) then
      fail s!"cannot save the state in {dir}"
    let bank := Resume.bankMagic ++ u64 c.slot ++ u64 log.flushed ++ c.bankHash ++ c.latest ++ LtHash.bytes c.sum ++ u64 c.supply ++ u64 c.height ++ u64 c.lamportsPerSignature ++ u64 c.signatures ++ c.recent
    if log.failed || !(← Sys.writeFileDurable s!"{dir}/bank.bin" dir bank) then
      fail s!"cannot save the state in {dir}"
    -- (the status cache saved with the state before is not needed now: bank.bin is on the disk)
    if from_ != c.slot then
      Sys.unlink s!"{dir}/processed-{from_}.bin"
  let mut s := from_ + 1
  while blocksDir != "" && s <= c.slot do
    dropBlock blocksDir keep s
    s := s + 1
  return saved

/-! ## Saving in slices (`--save-slices`)

A save (`World.save`, `checkpoint`) stops everything else for as long as it takes: on mainnet 0.6 to 1.5 s every 20
minutes or so, more with the account cache taking in what was saved (`remember`). With `--save-slices US` the same
save begins at the same point and is done a slice at a time, each about US microseconds at most, between blocks
(`Saving.slice`):

* the same records go to the log in the same order, and its index changes in the same way (`logPart`), each slice
  writing what it added, so that the index never points past what is written;
* then the same files, each on the disk before the next, bank.bin last; then the cache takes in what was held, a
  part at a time (`rememberPart`); then the block files no longer needed are deleted, a few at a time;
* `held` is from the start what `World.save` leaves, so the saves after are the same too; and what was held when
  the save began is in `World.saving` until it is done, read as the store's (`World.stored`), the store and the
  cache not having it all yet.

A stop at any moment leaves what one during `checkpoint` leaves: bank.bin, written last, says how long the log is,
and a run that goes on from it cuts off what lies after (`Accounts.Shard.reopen`). A save that falls due while one
is going on finishes that one first, and a run that stops finishes it before its last save.

The same here is the same as a save at once of the same `held`. Two runs over the same blocks need not hold their
accounts in the same order: an account takes its place in `held` when a block first meets it (one held already keeps
its place when it changes again), and with workers (`--workers`) a block meets its accounts as transactions are sent
and as their answers are kept, in the order the answers come (`step`), which varies from run to run and differs from
the order without workers. The status cache's transactions (processed-SLOT.bin) and the stake accounts changed
(stake-keys.bin) are kept in that order too. So the saves of two such runs can differ byte for byte while holding the
same accounts, each with the same bytes, and the same bank.bin, the log's length among it (the same records, in
another order). Nothing that is read depends on the order: `held` holds one version of each address, a log's index
finds an account by its address, the lattice hash is a sum, the same in any order, and the status cache is asked only
whether a transaction is in it (tests/replay_save_order.sh). The order changes only what costs time, never what is
read: which accounts the account cache keeps once it is full (`rememberPart` puts them in in that order), and which
addresses `hotKeys` writes down when there are more than it keeps. -/

/-- A save going on in slices. -/
structure Saving where
  /-- the slot saved -/
  slot : UInt64
  /-- what was held when the save began: what it writes, and what the cache then takes in -/
  held : Held
  /-- a checkpoint (`checkpoint`: the files in `dir` after the log), or the log alone (`World.save`) -/
  files : Bool
  dir : String
  /-- where the blocks executed since the state saved before (of slot `from_`) are, to be deleted ("" for none) -/
  blocksDir : String
  /-- where those block files go instead (`--keep-blocks`, `dropBlock`; "": deleted) -/
  keepDir : String
  from_ : UInt64
  /-- stake-keys.bin, the status cache, and bank.bin but for the log's length (`bankHead`, the length, `bankTail`) -/
  stakeKeys : ByteArray
  processed : Array (Array UInt64)
  bankHead : ByteArray
  bankTail : ByteArray
  /-- what is next: 0, the log; 1, its fsync; 2, stake-keys.bin; 3, processed-SLOT.bin; 4, bank.bin; 5, the cache
  takes in what was held, then is trimmed (`trim`); 6, the block files deleted, then what was held let go of; 7,
  nothing: done -/
  step : Nat
  /-- the next position of `held` (steps 0 and 5), or block of the status cache (step 3) -/
  at_ : Nat
  /-- processed-SLOT.bin as far as it is made (step 3) -/
  file : ByteArray
  /-- what is held stays held (`Held.staysAfterSave`): until it is copied (`copy`, the table as far as `copySlots`,
  the accounts as far as `copied`), so that blocks can change it while the save holds the old, it is held as it was:
  the copy is made first, a part at a time, and must be done before a block next changes what is held
  (`Saving.beforeSettle`) -/
  copying : Bool
  copy : Held
  copySlots : Nat
  copied : Nat
  /-- the next slot whose block files go (step 6) -/
  next : UInt64
  /-- how much of the log the disk has been asked to begin writing, and has written (`sync_file_range`) -/
  started : UInt64
  waited : UInt64
  /-- accounts the cache took in so far (`AccountCache.cPut`) -/
  puts : UInt64
  /-- when it began (µs), the slices so far, and the time they took: the longest, and all of them (µs) -/
  begun : UInt64
  slices : UInt64
  longest : UInt64
  total : UInt64
  /-- how many accounts were held (`held` is let go of a part at a time at the end, step 6) -/
  count : Nat
  /-- once the cache has taken in what was held (step 5): what it is trimmed to now, 0 its bound, 1 what memory
  allows (`goal`), and the clock's steps taken so far (`AccountCache.Cache.trimPart`) -/
  trim : Nat
  goal : UInt64
  trimSteps : UInt64

/-- Begins saving `w`'s held accounts as of `slot` (the log alone, as `World.save`; with `files`, as `checkpoint`, the
files given), or none if there is no log to save to. Returns the save and the world as it goes on, with what was held
in `saving`: holding what `World.save` leaves, the same accounts (`stays`: copied first, held as they were meanwhile)
or none. -/
def Saving.beginWith (w : World) (stays : Bool) (slot : UInt64) (files : Bool) (dir blocksDir keep : String) (from_ : UInt64)
    (stakeKeys : ByteArray) (processed : Array (Array UInt64)) (bankHead bankTail : ByteArray) : IO (Option (Saving × World)) := do
  if w.overlays.size == 0 then
    return none
  let held := w.held
  let copy : Held := ⟨Array.emptyWithCapacity held.slots.size, Array.emptyWithCapacity held.accounts.size, held.bytes,
    Array.emptyWithCapacity held.hashes.size, Array.emptyWithCapacity 0, ByteArray.empty, 0, none⟩
  let s : Saving := ⟨slot, held, files, dir, blocksDir, keep, from_, stakeKeys, processed, bankHead, bankTail, 0, 0, ByteArray.empty,
    stays, (if stays then copy else Held.empty 1), 0, 0, from_ + 1, w.logged, w.logged, 0, ← Sys.nowUs, 0, 0, 0,
    held.accounts.size, 0, 0, 0⟩
  return some (s, if stays then { w with saving := held } else { w with held := Held.empty heldSlots, saving := held })

/-- `Saving.beginWith`, holding then what `World.save` leaves. -/
def Saving.begin (w : World) (slot : UInt64) (files : Bool) (dir blocksDir keep : String) (from_ : UInt64)
    (stakeKeys : ByteArray) (processed : Array (Array UInt64)) (bankHead bankTail : ByteArray) : IO (Option (Saving × World)) :=
  Saving.beginWith w w.held.staysAfterSave slot files dir blocksDir keep from_ stakeKeys processed bankHead bankTail

/-- The copy of what is held (`Saving.copying`), made further until it is done or the clock (`Sys.nowUs`) passes `stopAt`
(at most `most` entries a part); once done, it is what is held: the same accounts, as `Held.afterSave` leaves them. -/
def Saving.copyWork (s0 : Saving) (w : World) (stopAt : UInt64) (most : Nat) : IO (Saving × World) := do
  let mut s := s0
  while s.copying do
    let src := s.held
    if s.copySlots >= src.slots.size && s.copied >= src.accounts.size then
      let c := s.copy
      let done : Held := ⟨c.slots, c.accounts, src.bytes, c.hashes, Array.replicate src.unsaved.size 0, ByteArray.empty,
        src.accounts.size, src.present⟩
      return ({ s with copying := false, copy := Held.empty 1 }, { w with held := done })
    -- (taken out, so that it grows in place)
    let c := s.copy
    s := { s with copy := Held.empty 1 }
    let (c2, slots, k) := Held.copyPart src c s.copySlots s.copied (min most 65536)
    s := { s with copy := c2, copySlots := slots, copied := k }
    if (← Sys.nowUs) >= stopAt then
      break
  return (s, w)

/-- Before a block changes what is held (`World.settle`): the copy of it done, if it is not yet. -/
def Saving.beforeSettle (s : Saving) (w : World) : IO (Saving × World) :=
  if s.copying then s.copyWork w 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF else pure (s, w)

/-- `Saving.begin` for `checkpoint`'s save of the final chain `c`. -/
def Saving.ofChain (w : World) (dir blocksDir keep : String) (from_ : UInt64) (c : Chain) : IO (Option (Saving × World)) :=
  Saving.begin w c.slot true dir blocksDir keep from_ w.stakeKeys c.processed (Resume.bankMagic ++ u64 c.slot)
    (c.bankHash ++ c.latest ++ LtHash.bytes c.sum ++ u64 c.supply ++ u64 c.height ++ u64 c.lamportsPerSignature ++ u64 c.signatures ++ c.recent)

/-- The world `w` with its first log `log`. -/
def World.withLog (w : World) (log : Accounts.Shard) : World :=
  let ⟨shards, overlays, held, below, top, keys, cache, saving⟩ := w
  ⟨shards, if h : 0 < overlays.size then overlays.set 0 log h else overlays, held, below, top, keys, cache, saving⟩

/-- Whether the index of the log of changes is doubling a part at a time (`Accounts.Shard.grow`, `gradual`). -/
def World.indexGrowing (w : World) : Bool :=
  if h : 0 < w.overlays.size then (w.overlays[0]'h).old != 0 else false

/-- The doubling of the log's index taken further (`Accounts.Shard.moveSome`), until it is done or the clock
(`Sys.nowUs`) passes `stopAt`, looked at after each part of 16,384 entries (of 16 `most` + 1 for a small `most`, as a
save in slices of a few positions has). -/
def World.growIndex (w : World) (stopAt : UInt64) (most : Nat) : IO World := do
  let part : UInt64 := if most >= 1024 then 16384 else most.toUInt64 * 16 + 1
  let mut out := w
  while out.indexGrowing do
    if h : 0 < out.overlays.size then
      out := out.withLog (← (out.overlays[0]'h).moveSome part)
    if (← Sys.nowUs) >= stopAt then
      break
  return out

/-- Does the save's work until it is done or the clock (`Sys.nowUs`) passes `stopAt`, in its order (`Saving.step`);
each step that writes a file is one slice's work at most. Returns the save and the world after; a part of the save
that fails stops the run, as in `checkpoint`. -/
def Saving.work (s0 : Saving) (w0 : World) (stopAt : UInt64) (most : Nat) : IO (Saving × World) := do
  let mut s := s0
  let mut w := w0
  -- (first the copy of what is held, which a block that comes to be final must find done)
  if s.copying then
    let (s2, w2) ← s.copyWork w stopAt most
    s := s2
    w := w2
    if s.copying || (← Sys.nowUs) >= stopAt then
      return (s, w)
  -- (then the doubling of the log's index, if one is going on: so that a slice stays short when it doubles)
  if w.indexGrowing then
    w ← w.growIndex stopAt most
    if w.indexGrowing || (← Sys.nowUs) >= stopAt then
      return (s, w)
  repeat
    if s.step == 0 then
      -- the log: the next records, written at once (the index then never points past what is written)
      if h : 0 < w.overlays.size then
        let (written, pending, k) ← logPart (w.overlays[0]'h) (ByteArray.emptyWithCapacity 262144) s.held s.slot s.at_ most stopAt
        let log ← written.flush pending
        if log.failed then
          fail s!"cannot save the state: the log of changes could not be written ({log.flushed} bytes long, {log.used} accounts in its index)"
        -- (the disk asked to begin writing it now, so that the fsync at the end has less to wait for:
        -- sync_file_range(SYNC_FILE_RANGE_WRITE))
        if s.files && log.flushed > s.started then
          let _ ← Sys.syscall 277 log.fd s.started (log.flushed - s.started) 2 0 0
        w := w.withLog log
        -- (the position starts again at 0 for the cache's part)
        let whole := k >= s.held.accounts.size
        s := { s with at_ := if whole then 0 else k, started := log.flushed, step := if whole then (if s.files then 1 else 5) else 0 }
      else
        s := { s with step := 5 }
    else if s.step == 1 then
      if h : 0 < w.overlays.size then
        let log := w.overlays[0]'h
        if s.waited < log.flushed then
          -- (what was written, waited for a MiB at a time, so that no slice waits long for the disk:
          -- sync_file_range(SYNC_FILE_RANGE_WAIT_BEFORE | WRITE | WAIT_AFTER); the fsync below still decides)
          let n := min 1048576 (log.flushed - s.waited)
          let _ ← Sys.syscall 277 log.fd s.waited n 7 0 0
          s := { s with waited := s.waited + n }
        else
          if !(← Sys.sync log.fd) then
            fail s!"cannot save the state in {s.dir}: the log of changes is not on the disk (fsync failed)"
          s := { s with step := 2 }
      else
        s := { s with step := 2 }
    else if s.step == 2 then
      if !(← Sys.writeFileDurable s!"{s.dir}/stake-keys.bin" s.dir s.stakeKeys) then
        fail s!"cannot save the state in {s.dir}"
      -- (processed-SLOT.bin is made next, a block at a time: as `StatusCache.save` makes it)
      s := { s with step := 3, at_ := 0, file := Wire.putU64 (ByteArray.emptyWithCapacity 1024) s.processed.size.toUInt64 }
    else if s.step == 3 then
      if s.at_ < s.processed.size then
        -- (a block at a time: a block of the status cache can hold thousands of signatures)
        let stop := min (s.at_ + 1) s.processed.size
        -- (taken out first, so that it grows in place)
        let made := s.file
        s := { s with file := ByteArray.empty }
        s := { s with file := StatusCache.saveBlocks made s.processed s.at_ stop, at_ := stop }
      else
        if !(← Sys.writeFileDurable s!"{s.dir}/processed-{s.slot}.bin" s.dir s.file) then
          fail s!"cannot save the state in {s.dir}"
        s := { s with step := 4, at_ := 0, file := ByteArray.empty }
    else if s.step == 4 then
      let written ← if h : 0 < w.overlays.size then
          (if (w.overlays[0]'h).failed then pure false
          else Sys.writeFileDurable s!"{s.dir}/bank.bin" s.dir (s.bankHead ++ u64 (w.overlays[0]'h).flushed ++ s.bankTail))
        else pure false
      if !written then
        fail s!"cannot save the state in {s.dir}"
      -- (the status cache saved with the state before is not needed now: bank.bin is on the disk)
      if s.from_ != s.slot then
        Sys.unlink s!"{s.dir}/processed-{s.from_}.bin"
      s := { s with step := 5 }
    else if s.step == 5 then
      if !w.cache.on then
        s := { s with step := 6 }
      else if s.at_ < s.held.accounts.size then
        let store := World.over w.shards w.overlays (Held.empty 1024)
        let ⟨shards, overlays, held, below, top, keys, cache0, saving⟩ := w
        let (cache, put, k) ← rememberPart store cache0 s.held s.at_ most stopAt
        let puts := s.puts + put
        if k >= s.held.accounts.size then
          cache.bump AccountCache.cPut puts
        w := ⟨shards, overlays, held, below, top, keys, cache, saving⟩
        s := { s with at_ := k, puts := puts }
      else
        -- (then trimmed, as `remember` trims it, a part at a time: to its bound, then to what memory allows)
        let ⟨shards, overlays, held, below, top, keys, cache0, saving⟩ := w
        let (cache, steps, done) ← cache0.trimPart (if s.trim == 0 then cache0.most else s.goal) s.trimSteps stopAt
        w := ⟨shards, overlays, held, below, top, keys, cache, saving⟩
        if !done then
          s := { s with trimSteps := steps }
        else if s.trim == 0 then
          match ← cache.memoryGoal with
          | some goal => s := { s with trim := 1, goal := goal, trimSteps := 0 }
          | none => s := { s with step := 6 }
        else
          s := { s with step := 6 }
    else if s.step == 6 then
      let mut slot := s.next
      while s.files && s.blocksDir != "" && slot <= s.slot do
        dropBlock s.blocksDir s.keepDir slot
        slot := slot + 1
        if slot - s.next >= most.toUInt64 || (slot % 32 == 0 && (← Sys.nowUs) >= stopAt) then
          break
      s := { s with next := slot }
      if !(s.files && s.blocksDir != "" && slot <= s.slot) then
        -- what was held is the store's now, and in the cache: let go of, a part at a time (each account it holds
        -- a reference let go, in memory seldom in the processor's cache: tens of milliseconds for a million)
        if s.held.accounts.size != 0 || s.held.hashes.size != 0 then
          -- (first the save lets go of it: the world's `saving` then holds it alone, once the caller has let go of
          -- the save as it was, from the next slice on; let go of while another holds it, it would be copied)
          s := { s with held := Held.empty 1 }
          if stopAt == 0xFFFFFFFFFFFFFFFF then
            -- (at once: let go of all of it with the save)
            w := { w with saving := Held.empty 1 }
            s := { s with step := 7 }
          else
            break
        else
          -- (taken apart, so that what was held is in `saving0` alone, and let go of in place)
          let ⟨shards, overlays, held, below, top, keys, cache, saving0⟩ := w
          let rest ← saving0.letGoPart most.toUInt64 stopAt
          let left := rest.accounts.size != 0 || rest.hashes.size != 0
          w := ⟨shards, overlays, held, below, top, keys, cache, if left then rest else Held.empty 1⟩
          s := { s with step := if left then 6 else 7 }
    if s.step == 7 then
      -- done
      w := { w with saving := Held.empty 1 }
      break
    if (← Sys.nowUs) >= stopAt then
      break
  return (s, w)

/-- One slice of the save: its work for about `budget` microseconds (0: until it is done), counted. -/
def Saving.slice (s : Saving) (w : World) (budget : UInt64) : IO (Saving × World) := do
  let from_ ← Sys.nowUs
  let (s2, w2) ← s.work w (if budget == 0 then 0xFFFFFFFFFFFFFFFF else from_ + budget) (if budget == 0 then 0xFFFFFFFFFFFFFFFF else 0xFFFFFFFF)
  let took := (← Sys.nowUs) - from_
  return ({ s2 with slices := s2.slices + 1, longest := max s2.longest took, total := s2.total + took }, w2)

/-- Whether it is done. -/
def Saving.done (s : Saving) : Bool := s.step == 7 && !s.copying

/-- What is said of a save done in slices: where, and what main waited for. -/
def Saving.line (s : Saving) (w : World) (now : UInt64) : String :=
  s!"state        {if s.files then "saved" else "held accounts written to the log"} at slot {s.slot}: {s.count} accounts were held, the log is {Fmt.thousands w.logged} bytes · in {s.slices} slices over {(now - s.begun) / 1000} ms: the longest {s.longest / 1000} ms, {s.total / 1000} ms in all"

/-- A slice of the save going on, if there is one (`budget` 0: all that is left of it), said when it is done (with
none, a slice of the doubling of the log's index, if one is going on: `World.growIndex`): the
save still going on, the world, and the slot whose state is saved (`savedSlot`, or the save's once its files are
written). Once the save is done, memory is given back past `reserve` (`giveBackIf`, said if `say`). -/
def Saving.sliceOf (saving : Option Saving) (w : World) (budget : UInt64) (savedSlot : UInt64) (reserve : UInt64)
    (say : Bool) : IO (Option Saving × World × UInt64) := do
  match saving with
  | none =>
    -- (with no save going on, the doubling of the log's index, if one is, for as long: 2 ms with no slices)
    if !w.indexGrowing then
      return (none, w, savedSlot)
    return (none, ← w.growIndex ((← Sys.nowUs) + (if budget == 0 then 2000 else budget)) 0xFFFFFFFF, savedSlot)
  | some sv =>
    let (sv2, w2) ← sv.slice w budget
    if sv2.done then
      IO.println (sv2.line w2 (← Sys.nowUs))
      giveBackIf true reserve say
      return (none, w2, if sv2.files then sv2.slot else savedSlot)
    else
      return (some sv2, w2, savedSlot)

/-- Before a settle, the copy of what is held done for the save going on, if there is one (`Saving.beforeSettle`). -/
def Saving.beforeSettleOf (saving : Option Saving) (w : World) : IO (Option Saving × World) := do
  match saving with
  | none => return (none, w)
  | some sv =>
    let (sv2, w2) ← sv.beforeSettle w
    return (some sv2, w2)

/-- How blocks are executed and what is said of them (see `usage`). -/
structure Options where
  live : Bool
  lines : Bool
  timing : Bool
  follow : Bool
  /-- the transaction traced, in the block of `traceSlot` (0: the first block), and its cap of units -/
  trace : Nat
  traceSlot : UInt64
  cap : UInt64
  /-- as a leader, choose which of the block's transactions go in (`Leader`), passing over the others; else
  the block is one received, and dead if Agave would find it so (`Leader.repeated`, `Leader.Tracker`) -/
  choose : Bool
  /-- (`--leader-index`) as a leader, the block's costs kept with an index of its accounts (`Leader.Costs.fitsIn`) -/
  leaderIndex : Bool := false
  /-- (`--leader-deadline`) as a leader, the transactions held that have not run when the slot's time is up are
  left out, and the block is closed; without it all held at the slot's start run, however long they take -/
  leaderDeadline : Bool := false
  /-- where a stop is said, with its reason (`stopAt`; "" for nowhere) -/
  stopFile : String
  /-- the status cache of the slots before the snapshot (`StatusCache`): asked while the chain's own holds fewer
  than 151 blocks (empty on a run that goes on from a saved state, whose own holds them) -/
  snapshot : StatusCache.Cache
  /-- the regime the cluster's genesis starts its slots in (`SlotTime.ofGenesis`; `--genesis`, else `legacy`) -/
  genesis : SlotTime.Regime
  /-- with workers, how what to send next is picked (`Parallel.choose`; `--dispatch`, 0 as it always was) -/
  dispatch : Nat
  /-- the most bytes of programs' code each worker holds (`Parallel.Worker.request`; `--program-cache`, 0: no bound) -/
  programCache : UInt64
  /-- how many processes work out an epoch's stake rewards at its first block (`turnWith`; `--reward-workers`, 0: this one) -/
  rewardWorkers : Nat
  /-- work out here too what the signature checkers send for the signature-checking programs' instructions,
  and stop at the first difference (`--check-precompiles`) -/
  checkCodes : Bool
  /-- where BLAKE3's own code was put to be run (`--blake3 native`: `Blake3.nativeEntry`), for the lattice hash;
  0: the Lean code -/
  blake3 : UInt64
  /-- before each block runs, ask the kernel to start reading where the store keeps the accounts it names that are
  not held, all at once (`World.hint`; `--store-hints`) -/
  storeHints : Bool := false
  /-- the stake and vote accounts the epoch's turn reads, kept in memory as blocks are made final (`StakesCache`;
  `--stakes-cache`): the address of its header, 0 for none (the turn reads them from the world) -/
  stakesCache : UInt64 := 0
  /-- with workers, a `timing` line after each block splitting the time of its last transaction's chain
  (`CritPath`; `--critical-path`). Only clocks are read: nothing is decided by them -/
  criticalPath : Bool := false
  /-- a `conflicts` line after each block: how many of its transactions could have started before the block before
  it ended (`Conflicts`; `--conflicts`). Only counted: nothing is run differently -/
  conflicts : Bool := false
  /-- with workers, the programs of the transactions sent to them registered here only as far as which version each
  is, not read, parsed nor verified (`Bank.withProgramStubs`): read when one is first to run here
  (`--main-program-stubs`) -/
  mainStubs : Bool := false

/-- Options with nothing asked for: nothing printed or traced, no stop file, an empty status cache, the legacy slot
time, no workers' settings but the default program cache, the Lean code for BLAKE3. What the benchmarks in
deploy/ec2/bench run blocks with (a field added to `Options` is added here, and they need not change). -/
def Options.plain : Options :=
  ⟨false, false, false, false, Sbpf.notFound, 0, 0, false, false, false, "", StatusCache.empty, SlotTime.legacy, 0, Parallel.programCacheDefault,
    0, false, 0, false, 0, false, false, false⟩

def addressOf (book : Array (ByteArray × UInt64)) (id : ByteArray) : UInt64 := Id.run do
  for x in book do
    if x.1 == id then
      return x.2
  return 0

/-- Sends a block's shreds as its leader (`key`, at position `me` of the epoch's `nodes` in turbine order):
each to the root of its tree, and to `next` (the leader four slots on; 0 for none). Returns how many shreds
had a root with an address. -/
def broadcast (sock : UInt64) (shreds : Array ByteArray) (nodes : Array Snapshot.Voter) (me : Nat) (key : ByteArray)
    (book : Array (ByteArray × UInt64)) (next : UInt64) : IO Nat := do
  let mut sent := 0
  for p in shreds do
    let h := Shred.parse p
    let order := Turbine.tree nodes me (Turbine.rng key h.slot h.isData h.index true) 1
    let root := if hr : 0 < order.size then (if hn : order[0] < nodes.size then nodes[order[0]].vote else ByteArray.empty) else ByteArray.empty
    let addr := addressOf book root
    if addr != 0 then
      let _ ← Sys.sendTo sock (addr >>> 16).toUInt32 (addr &&& 0xFFFF).toUInt16 p
      sent := sent + 1
    if next != 0 && next != addr then
      let _ ← Sys.sendTo sock (next >>> 16).toUInt32 (next &&& 0xFFFF).toUInt16 p
  return sent

/-- The certificates of the footer of this node's block for `slot`: none that it is final, and the reward
certificates the vote service wrote for the slot eight before (in `path`: each slot, the length, the
footer's bytes) if they hold for the slot's validators `s`, waited for until `till` (ms); empty for none. -/
def rewardsFor (path : String) (slot version : UInt64) (s : Alpenglow.Signers) (till : UInt64) : IO ByteArray := do
  repeat
    let f ← Sys.readFile path 0x100000
    let mut o := 0
    while o + 12 <= f.size do
      let len := (Wire.u32 f (o + 8)).toNat
      if Wire.u64 f o + 8 == slot && o + 12 + len <= f.size then
        let certs := (ByteArray.empty.push 0) ++ f.extract (o + 12) (o + 12 + len)
        let c := Alpenglow.parse certs
        return if c.error == "" && c.rewardSlot + 8 == slot && Alpenglow.rewardsProven c s version then certs else ByteArray.empty
      o := o + 12 + len
    if (← Sys.monoMs) >= till then
      break
    IO.sleep 5
  return ByteArray.empty

/-- A block being made by this node as the slot's leader, sent as it is made (`lead`): who makes it, for
which slot; where its shreds go (`live`: sent at all; the epoch's `nodes` in turbine order, this node's
place `me` among them, where each takes shreds `book`, and the leader four slots on, `next`); how far it has
got (the next shred's index, the root of the last set, the hash of the last entry, the data shreds made and
how many shreds in all, and the entries not yet sent with their bytes); the transactions offered, as sent
and when each came (ms); where more come from (`intake`) and until when (ms; 0: only those offered); and the
time it is made at (nanoseconds; 0 for when it ends) and the bounds on it; where the vote service writes the
reward certificates (`rewardsFor`; "" for none), the validators who must have signed them, and the footer's
certificates as made. An empty `seed`: none. -/
structure Stream where
  seed : ByteArray
  key : ByteArray
  slot : UInt64
  parent : UInt64
  version : UInt64
  live : Bool
  sock : UInt64
  nodes : Array Snapshot.Voter
  me : Nat
  book : Array (ByteArray × UInt64)
  next : UInt64
  index : UInt64
  root : ByteArray
  hash : ByteArray
  data : Array ByteArray
  count : UInt64
  groups : Array (Array ByteArray)
  bytes : UInt64
  offered : Array ByteArray
  times : Array UInt64
  intake : Ipc.Ring
  deadline : UInt64
  time : UInt64
  low : UInt64
  high : UInt64
  rewards : String
  signers : Alpenglow.Signers
  certs : ByteArray
  /-- (with --timing) a line for each piece cut into shreds: when, how long making and sending them took -/
  trace : Bool
  deriving Inhabited

def noStream : Stream :=
  ⟨ByteArray.empty, ByteArray.empty, 0, 0, 0, false, 0, Array.emptyWithCapacity 0, 0, Array.emptyWithCapacity 0, 0, 0,
    ByteArray.empty, ByteArray.empty, Array.emptyWithCapacity 0, 0, Array.emptyWithCapacity 0, 0, Array.emptyWithCapacity 0,
    Array.emptyWithCapacity 0, ⟨0, 0, 0, ⟨0⟩⟩, 0, 0, 0, 0, "", Alpenglow.signers 0 (Array.emptyWithCapacity 0), ByteArray.empty, false⟩

/-- The block of `slot` on `parent` that `seed` (public key `key`) makes from the transactions `offered`
(which came at `times`), sent nowhere, waiting for nothing more. -/
def Stream.start (seed key : ByteArray) (slot parent version : UInt64) (offered : Array ByteArray) (times : Array UInt64) : Stream :=
  { noStream with
    seed := seed, key := key, slot := slot, parent := parent, version := version, offered := offered, times := times,
    data := Array.emptyWithCapacity 1024, groups := Array.emptyWithCapacity 16 }

/-- `piece` cut into shreds (`Shred.make`: whole sets, chained on; with `ticks` of the slot passed; the slot's
last if `last`), and sent at once if the stream is live. -/
def Stream.cut (s : Stream) (piece : ByteArray) (ticks : UInt64) (last : Bool) : IO Stream := do
  let began ← if s.trace then Sys.nowUs else pure 0
  let (shreds, root) := Shred.make s.seed s.key s.slot s.parent s.version ticks s.index last s.root piece
  let mut data := s.data
  for p in shreds do
    if (Shred.parse p).isData then
      data := data.push p
  let made ← if s.trace then Sys.nowUs else pure 0
  if s.live then
    let _ ← broadcast s.sock shreds s.nodes s.me s.key s.book s.next
  if s.trace then
    let sent ← Sys.nowUs
    IO.println s!"timing: slot {s.slot}: shreds at {began}: {piece.size} bytes, {shreds.size} shreds (to {s.count + shreds.size.toUInt64}), made in {made - began} us, sent in {sent - made} us{if last then ", the last" else ""}"
  return { s with root := root, index := s.index + (shreds.size / 2).toUInt64, data := data, count := s.count + shreds.size.toUInt64 }

/-- The entries waiting, as one batch, chained on from the last entry, and sent. -/
def Stream.flush (s : Stream) : IO Stream := do
  if s.groups.size == 0 then
    return s
  let (batch, last) := Block.entries s.hash s.groups
  { s with hash := last, groups := Array.emptyWithCapacity 16, bytes := 0 }.cut batch 0 false

/-- `tx` (as sent) in the entries waiting: in the last, or a new one when that holds 64. -/
def Stream.add (s : Stream) (tx : ByteArray) : Stream :=
  let last : Array ByteArray := if h : 0 < s.groups.size then s.groups[s.groups.size - 1] else Array.emptyWithCapacity 0
  if h : 0 < s.groups.size ∧ last.size < 64 then
    { s with groups := s.groups.set (s.groups.size - 1) (last.push tx) (by omega), bytes := s.bytes + tx.size.toUInt64 }
  else
    { s with groups := s.groups.push ((Array.emptyWithCapacity 64 : Array ByteArray).push tx), bytes := s.bytes + 48 + tx.size.toUInt64 }

/-- The bytes past which a batch of entries is sent: two sets' worth, less one transaction. -/
def batchBytes : UInt64 := 2 * 30816 - 1232

/-- Transactions arriving at the stream's `intake` (as sent): those that come within 10 ms of the first, or
none if none comes before `till` (ms). -/
def Stream.take (s : Stream) (till : UInt64) : IO (Array ByteArray) := do
  let mut got : Array ByteArray := Array.emptyWithCapacity 64
  let mut stop := till
  repeat
    let now ← Sys.monoMs
    if now >= stop || got.size >= 4096 then
      break
    match ← s.intake.recv (stop - now) with
    | none => pure ()
    | some m =>
      if got.size == 0 then
        stop := min till (now + 10)
      got := got.push m.data
  return got

/-- A block's plan for its workers: the accounts each transaction uses (its addresses, and with whether it
may write each), which earlier ones each waits for, the places of their accounts and the address first
entered at each, one more than the last that may write at each place, whether each writes an address table
another takes from, and from those how many each waits for, whom each frees once kept, and those free to
go at once (`Parallel.plan`, `Parallel.tableWriters`, `Parallel.order`). -/
structure Plan where
  planned : Array (Array ByteArray)
  uses : Array (Array (ByteArray × Bool))
  deps : Array (Array Nat)
  places : Array (Array Nat)
  firsts : Array ByteArray
  writers : Array UInt64
  writesTable : Array Bool
  waits : Array Nat
  unlocks : Array (Array Nat)
  free : Array Nat

/-- What was worked out ahead for a block (`slot` 0: nothing), while the block it is built on (`parent`,
`parentId`) ran: the keys of the first `pairs.size` of its transactions `txs` (`Leader.keys`); once all are
there (`seenAll`), their first words, and whether one repeats another of the block or one of the first
`checked` blocks of `older` (`hit`: the blocks of the parent's status cache that the block's will keep);
the uses of the first `planned.size` transactions (`usesOf`), with every address table they read
(`tables`); once all are there, the plan (`done`); and the first `before` transactions found not to be in the
snapshot's status cache (`old`: the next one is, or there is no need to ask). -/
structure Ahead where
  slot : UInt64
  id : ByteArray
  parent : UInt64
  parentId : ByteArray
  txs : Array Tx.Transaction
  pairs : Array (UInt64 × UInt64)
  seen : Set64
  seenAll : Bool
  hit : Bool
  older : Array (Array UInt64)
  checked : Nat
  planned : Array (Array ByteArray)
  uses : Array (Array (ByteArray × Bool))
  tables : Array ByteArray
  planning : Parallel.Planning
  started : Bool
  plan : Plan
  done : Bool
  before : Nat
  old : Bool

def Plan.empty : Plan := ⟨Array.emptyWithCapacity 0, Array.emptyWithCapacity 0, Array.emptyWithCapacity 0,
  Array.emptyWithCapacity 0, Array.emptyWithCapacity 0, Array.emptyWithCapacity 0, Array.emptyWithCapacity 0,
  Array.emptyWithCapacity 0, Array.emptyWithCapacity 0, Array.emptyWithCapacity 0⟩

def Ahead.none : Ahead := ⟨0, ByteArray.empty, 0, ByteArray.empty, Array.emptyWithCapacity 0, Array.emptyWithCapacity 0,
  Set64.create 1, false, false, Array.emptyWithCapacity 0, 0, Array.emptyWithCapacity 0, Array.emptyWithCapacity 0,
  Array.emptyWithCapacity 0, Parallel.Planning.start (Array.emptyWithCapacity 0), false, Plan.empty, false, 0, false⟩

/-- A block executed: the chain it leaves; why it cannot be a block (empty if it can: its bank hash is
another matter); its signatures, and how many of them did not verify; the positions of the transactions
that were charged (as a leader: that were chosen, of `stream.offered`); and as a leader, its block as made. -/
structure Executed where
  chain : Chain
  error : String
  signatures : UInt64
  bad : UInt64
  kept : Array Nat
  stream : Stream
  /-- the workers that ran its transactions, as they are now (`Parallel`) -/
  workers : Array Parallel.Worker
  /-- where its time went, in microseconds, and how many transactions ran where (`Phase`) -/
  phases : Array UInt64
  /-- what was worked out meanwhile for the block expected next (`step`) -/
  ahead : Ahead

/-! Where the executor's time goes. Every microsecond of `main`'s loop is counted in exactly one phase, so
that over an interval the phases add up to its length; `step` counts its own, and the rest of the time it
took (the bank hash, the chain it leaves) is `close`. Only clocks are read: nothing is decided by them. Work
that is not IO may be done where its result is first needed, and then counts in that phase.

With each clock reading the process's major page faults are read too (`Sys.majorFaults`), and those since
the last reading are counted in the same phase (from `faultBase`): a phase whose time goes with its faults
was waiting for the disk (the store's pages read in), one whose faults stay near 0 was not. -/
namespace Phase
-- (`step`: a block executed)
/-- the status cache asked, and the signature checkers told of the block -/
def cache : Nat := 0
/-- the new bank: the clock and recent hashes, an epoch's turn, the stake rewards paid -/
def bank : Nat := 1
/-- with workers: the block told to them, the accounts each transaction uses, and the order -/
def plan : Nat := 2
/-- transactions' accounts read and sent to the workers -/
def send : Nat := 3
/-- waiting for the workers' answers -/
def wait : Nat := 4
/-- the accounts of a transaction run here, read -/
def load : Nat := 5
/-- a transaction run here -/
def run : Nat := 6
/-- a worker's answer taken in -/
def take : Nat := 7
/-- what a transaction changed, kept (and sent aside to be hashed) -/
def keep : Nat := 8
/-- the hashes sent aside, waited for at the block's end -/
def drain : Nat := 9
/-- the footer: votes credited, fees, the sysvars it closes with -/
def footer : Nat := 10
/-- the lattice hash moved by what changed -/
def lattice : Nat := 11
/-- waiting for the signature checkers -/
def checks : Nat := 12
/-- the rest of `step`: the bank hash, the chain it leaves -/
def close : Nat := 13
-- (`main`)
/-- blocks read from the directory -/
def blocks : Nat := 14
/-- the next final block found, and its finality certificate checked -/
def certs : Nat := 15
/-- the node asked for the tip, and the fetchers for blocks -/
def ask : Nat := 16
/-- a block made final: its changes settled into the final world, the chains executed ahead pruned -/
def settle : Nat := 17
/-- the state saved (`checkpoint`), or the held accounts written to the log -/
def save : Nat := 18
/-- blocks made as a leader (or as if this node were one) -/
def lead : Nat := 19
/-- asleep: no block could be executed or made final -/
def sleep : Nat := 20
/-- the rest of the loop: signals, the transactions received, the vote service, the status written -/
def loop : Nat := 21
/-- how many of the above (each in microseconds; they add up to the time measured) -/
def timed : Nat := 22
-- (counts, not times)
/-- transactions run here -/
def here : Nat := 22
/-- transactions run on the workers -/
def onWorkers : Nat := 23
/-- microseconds the workers took to run them, by their own clocks -/
def workerUs : Nat := 24
/-- blocks executed (ahead of being final too) -/
def steps : Nat := 25
/-- when the last phase ended (`Sys.nowUs`) -/
def mark : Nat := 26
/-- the major page faults in each timed phase: at `faultBase + p` for phase `p` -/
def faultBase : Nat := 27
/-- the process's major page faults when the last phase ended (`Sys.majorFaults`) -/
def faultMark : Nat := 49
-- (the workers, for the `workers` line: `workersLine`)
/-- the times `step`'s loop waited for an answer (`wait`); at each, added up: the workers that run transactions
with none in hand, the transactions free to go but not sent, and those not sent that wait for others -/
def waits : Nat := 50
def emptySum : Nat := 51
def readySum : Nat := 52
def blockedSum : Nat := 53
/-- the same three, each times the microseconds of that wait -/
def emptyUs : Nat := 54
def readyUs : Nat := 55
def blockedUs : Nat := 56
/-- transactions sent to a worker with others in hand: how many, the microseconds from their sending to the
worker starting them, added up, and the most of one -/
def queued : Nat := 57
def queuedUs : Nat := 58
def queuedMost : Nat := 59
/-- the same, of those sent to a worker with none in hand -/
def picked : Nat := 60
def pickedUs : Nat := 61
def pickedMost : Nat := 62
/-- for each worker, from `byWorker + perWorker * wi`: its answers; the microseconds it worked after sending
an answer before it looked for the next message, added up, and the most once; and of its transactions that
were sent to it before it sent the answer before theirs: how many, the microseconds from that answer to it
starting them, added up, and the most of one -/
def byWorker : Nat := 63
def perWorker : Nat := 6
def workersMost : Nat := 33
def size : Nat := byWorker + perWorker * workersMost

def names : Array String := #["cache", "bank", "plan", "send", "wait", "load", "run", "take", "keep", "drain",
  "footer", "lattice", "checks", "close", "blocks", "certs", "ask", "settle", "save", "lead", "sleep", "loop"]

def at_ (us : Array UInt64) (p : Nat) : UInt64 := if h : p < us.size then us[p] else 0

/-- `us` with `v` added at `p`. -/
def add (us : Array UInt64) (p : Nat) (v : UInt64) : Array UInt64 :=
  if h : p < us.size then us.set p (us[p] + v) h else us

/-- `us` with `v` at `p`. -/
def put (us : Array UInt64) (p : Nat) (v : UInt64) : Array UInt64 :=
  if h : p < us.size then us.set p v h else us

/-- Nothing counted yet, from now. -/
def start : IO (Array UInt64) := do
  let now ← Sys.nowUs
  return put (put (Array.replicate size 0) mark now) faultMark (← Sys.majorFaults)

/-- Nothing counted yet, from when `us` was last marked. -/
def restart (us : Array UInt64) : Array UInt64 :=
  put (put (Array.replicate size 0) mark (at_ us mark)) faultMark (at_ us faultMark)

/-- The major page faults counted in phase `p`. -/
def faultsIn (us : Array UInt64) (p : Nat) : UInt64 := at_ us (faultBase + p)

/-- `us` with `v` at `p` if it is more than what is there. -/
def keepMost (us : Array UInt64) (p : Nat) (v : UInt64) : Array UInt64 :=
  if h : p < us.size then (if v > us[p] then us.set p v h else us) else us

/-- Whether the workers' count at `k` is the most of one, not a sum. -/
def isMost (k : Nat) : Bool :=
  k == queuedMost || k == pickedMost || (k >= byWorker && ((k - byWorker) % perWorker == 2 || (k - byWorker) % perWorker == 5))

/-- `us` with a wait for an answer counted (`waits`): `empty` workers that run transactions had none in hand,
`ready` transactions were free to go but not sent, `blocked` not sent waited for others, for `waited`
microseconds. -/
def waitSeen (us : Array UInt64) (empty ready blocked waited : UInt64) : Array UInt64 :=
  let us := add (add (add (add us waits 1) emptySum empty) readySum ready) blockedSum blocked
  add (add (add us emptyUs (empty * waited)) readyUs (ready * waited)) blockedUs (blocked * waited)

/-- The top bit of when a transaction was sent (`step`'s `sentAt`): its worker had others in hand. -/
def behind : UInt64 := 0x8000000000000000

/-- `us` with what worker `wi`'s answer `b` says of its time counted, for a transaction sent at `sent`
(`Sys.nowUs`, with `behind`): see `queued`, `picked` and `byWorker`. -/
def answerSeen (us0 : Array UInt64) (wi : Nat) (sent : UInt64) (b : ByteArray) : Array UInt64 := Id.run do
  let (after, answered, began) := Parallel.timesOf b
  if began == 0 then
    return us0
  let sentUs := sent &&& ~~~behind
  let waited := if began >= sentUs then began - sentUs else 0
  let mut us := us0
  if sent &&& behind != 0 then
    us := keepMost (add (add us queued 1) queuedUs waited) queuedMost waited
  else
    us := keepMost (add (add us picked 1) pickedUs waited) pickedMost waited
  if wi < workersMost then
    let p := byWorker + perWorker * wi
    us := keepMost (add (add us p 1) (p + 1) after) (p + 2) after
    -- (sent to it before it sent the answer before: from that answer on, only the worker kept it waiting)
    if answered != 0 && sentUs <= answered then
      let gap := if began >= answered then began - answered else 0
      us := keepMost (add (add us (p + 3) 1) (p + 4) gap) (p + 5) gap
  return us

/-- `us` with the time since it was last marked added at `p`, and the major page faults since then too, and
marked now. -/
def lap (us : Array UInt64) (p : Nat) : IO (Array UInt64) := do
  let now ← Sys.nowUs
  let faults ← Sys.majorFaults
  let was := at_ us mark
  let wasFaults := at_ us faultMark
  let us := add us p (if now >= was then now - was else 0)
  let us := if p < timed then add us (faultBase + p) (if faults >= wasFaults then faults - wasFaults else 0) else us
  return put (put us mark now) faultMark faults

/-- `us` with a block's `step` added, which began when `us` was last marked and ended now: what it did not
count is `close`. -/
def ofStep (us0 step : Array UInt64) : IO (Array UInt64) := do
  let now ← Sys.nowUs
  let faults ← Sys.majorFaults
  let was := at_ us0 mark
  let took := if now >= was then now - was else 0
  let wasFaults := at_ us0 faultMark
  let faulted := if faults >= wasFaults then faults - wasFaults else 0
  let mut us := us0
  let mut counted : UInt64 := 0
  for hk : k in [0:min step.size mark] do
    have : k < min step.size mark := hk.upper
    let v := step[k]'(by omega)
    us := add us k v
    if k < timed then
      counted := counted + v
  let mut countedFaults : UInt64 := 0
  for p in [0:timed] do
    let v := faultsIn step p
    us := add us (faultBase + p) v
    countedFaults := countedFaults + v
  us := add us (faultBase + close) (if faulted >= countedFaults then faulted - countedFaults else 0)
  -- (the workers': added up, or the most kept)
  for k in [waits:size] do
    us := if isMost k then keepMost us k (at_ step k) else add us k (at_ step k)
  return put (put (add (add us close (if took >= counted then took - counted else 0)) steps 1) mark now) faultMark faults

/-- The sum of the timed phases. -/
def total (us : Array UInt64) : UInt64 := Id.run do
  let mut t : UInt64 := 0
  for hk : k in [0:min us.size timed] do
    have : k < min us.size timed := hk.upper
    t := t + us[k]'(by omega)
  return t

/-- The major page faults of all the timed phases. -/
def totalFaults (us : Array UInt64) : UInt64 := Id.run do
  let mut t : UInt64 := 0
  for p in [0:timed] do
    t := t + faultsIn us p
  return t

/-- An interval of `us` microseconds that `phases` divide, in which `final` blocks were made final, as JSON;
`faults`: the major page faults in each phase, by the same names, and `workers` those of the processes that
run transactions (`faultsOf`). -/
def json (phases : Array UInt64) (us final workerFaults : UInt64) : String := Id.run do
  let mut s := s!"\{\"us\": {us}, \"final\": {final}, \"executed\": {at_ phases steps}, \"here\": {at_ phases here}, \"onWorkers\": {at_ phases onWorkers}, \"workerUs\": {at_ phases workerUs}"
  for hk : k in [0:names.size] do
    s := s ++ s!", \"{names[k]}\": {at_ phases k}"
  s := s ++ s!", \"faults\": \{\"all\": {totalFaults phases}, \"workers\": {workerFaults}"
  for hk : k in [0:names.size] do
    s := s ++ s!", \"{names[k]}\": {faultsIn phases k}"
  return s ++ "}}"

/-- The same, as a line: each phase in milliseconds. -/
def line (phases : Array UInt64) (us final workerFaults : UInt64) : String := Id.run do
  let mut s := s!"phases       {us / 1000} ms, {final} blocks final, {at_ phases steps} executed:"
  for hk : k in [0:names.size] do
    s := s ++ s!" {names[k]} {at_ phases k / 1000}"
  s := s ++ s!" (ms; {at_ phases here} transactions run here, {at_ phases onWorkers} on the workers, who took {at_ phases workerUs / 1000} ms)"
  -- (the major page faults: in all, then those of each phase that had any)
  s := s ++ s!"; major faults {totalFaults phases}"
  for hk : k in [0:names.size] do
    if faultsIn phases k != 0 then
      s := s ++ s!" {names[k]} {faultsIn phases k}"
  return s ++ s!", the workers' {workerFaults}"

/-- `n / d` to a tenth (0 if `d` is 0). -/
def ratio (n d : UInt64) : String := Fmt.tenths (if d == 0 then 0 else n * 10 / d)

/-- The workers in an interval, as a line (microseconds):
- at the waits for an answer (`waits`), on average, and weighed by the time each took: the workers that run
  transactions with none in hand (`empty`), the transactions free to go not sent (`ready`), and those not
  sent that wait for others (`blocked`);
- the transactions sent to a worker with others in hand (`behind others`), and those sent to one with none:
  how many, and from their sending to the worker starting them, added up and the most of one;
- for each worker that answered (`w` and its number): its answers, then the time it worked after sending an
  answer before it looked for the next message (added up/the most once), and of its transactions sent to it
  before it sent the answer before theirs, how many, then from that answer to it starting them (added up/the
  most of one).
The time between blocks, when no worker runs a transaction, is that of the phases outside `send`, `wait`,
`load`, `run`, `take` and `keep` (`line`). -/
def workersLine (us : Array UInt64) : String := Id.run do
  let n := at_ us waits
  let w := at_ us wait
  let mut s := s!"workers      at {n} waits for an answer, on average: {ratio (at_ us emptySum) n} empty, {ratio (at_ us readySum) n} ready, {ratio (at_ us blockedSum) n} blocked"
  s := s ++ s!" (by the time waited: {ratio (at_ us emptyUs) w}, {ratio (at_ us readyUs) w}, {ratio (at_ us blockedUs) w})"
  s := s ++ s!"; sent behind others {at_ us queued}, waited {at_ us queuedUs} us (most {at_ us queuedMost})"
  s := s ++ s!"; sent to an empty worker {at_ us picked}, waited {at_ us pickedUs} us (most {at_ us pickedMost})"
  s := s ++ "; by worker, answers: after answering us/most, next already there: count, answer to start us/most:"
  for wi in [0:workersMost] do
    let p := byWorker + perWorker * wi
    if at_ us p != 0 then
      s := s ++ s!" w{wi} {at_ us p}: {at_ us (p + 1)}/{at_ us (p + 2)}, {at_ us (p + 3)}: {at_ us (p + 4)}/{at_ us (p + 5)}"
  return s

end Phase

/-- Where a block's `accounts read` went beyond its phases (`step`, with workers; for the `timing` line that
splits it, `Reads.line`). Only clocks are read: nothing is decided by them.

- sending: µs reading the accounts of the transactions sent (`gather`, and the code a worker lacks: `lookups`);
  the programs registered here meanwhile (`Bank.withPrograms`: read and verified), how many, in how many µs, and
  the slowest (µs, its address and its code's bytes);
- waiting: µs of the waits spent working out the footer ahead (`footerUs`), and the block expected next
  (`aheadUs`);
- on the workers (`Parallel.Loads`, with their answers): the programs they registered, in how many µs (added up
  over the workers), the largest (bytes, address); the transactions in which machine code grew (runs translated
  as they first ran), their µs, the most it grew (bytes, address), and by how many bytes it grew in all, with the
  time translating them took at the rate `translateNs` (an estimate: the clock is not read inside translating);
  and the longest a worker took over one transaction (µs, which);
- how many times every program was forgotten (an account of an older loader changed), and by which account;
  and how many programs workers were told to forget to stay within `--program-cache` (`evicted`). -/
structure Reads where
  lookups : UInt64
  loads : UInt64
  loadUs : UInt64
  loadMost : UInt64
  loadKey : ByteArray
  loadBytes : UInt64
  footerUs : UInt64
  aheadUs : UInt64
  workerLoads : UInt64
  workerLoadUs : UInt64
  workerBytes : UInt64
  workerKey : ByteArray
  cold : UInt64
  coldUs : UInt64
  grew : UInt64
  grewKey : ByteArray
  longest : UInt64
  longestTx : Nat
  forgets : UInt64
  forgetKey : ByteArray
  evicted : UInt64
  grewAll : UInt64

def Reads.none : Reads := ⟨0, 0, 0, 0, ByteArray.empty, 0, 0, 0, 0, 0, 0, ByteArray.empty, 0, 0, 0, ByteArray.empty, 0, 0, 0,
  ByteArray.empty, 0, 0⟩

/-- About how many ns translating a byte of machine code takes (`Sbpf.Program.extend`, lazily, as runs first run):
9 to 16 on the dev box (c7i), by deploy/ec2/bench/program_load.lean's token transactions, cold less warm. -/
def translateNs : UInt64 := 13

/-- `r` with what registering programs here took noted: `us`, on a machine that had `from_` registered and now is `m`. -/
def Reads.loaded (r : Reads) (from_ : Nat) (m : Sbpf.Machine) (us : UInt64) : Reads := Id.run do
  let l := Parallel.registeredIn from_ m us
  if l.count == 0 then
    return r
  let mut out := { r with loads := r.loads + l.count, loadUs := r.loadUs + us }
  if us >= out.loadMost then
    out := { out with loadMost := us, loadKey := l.key, loadBytes := l.bytes }
  return out

/-- `r` with what worker answer `b` for transaction `t` says noted (`Parallel.loadsOf`, `Parallel.tookOf`). -/
def Reads.answer (r : Reads) (b : ByteArray) (t : Nat) : Reads := Id.run do
  let l := Parallel.loadsOf b
  let took := Parallel.tookOf b
  let mut out := r
  if l.count != 0 then
    out := { out with workerLoads := out.workerLoads + l.count, workerLoadUs := out.workerLoadUs + l.us }
    if l.bytes >= out.workerBytes then
      out := { out with workerBytes := l.bytes, workerKey := l.key }
  if l.coldUs != 0 then
    out := { out with cold := out.cold + 1, coldUs := out.coldUs + l.coldUs, grewAll := out.grewAll + l.grewAll }
    if l.grew > out.grew then
      out := { out with grew := l.grew, grewKey := l.grewKey }
  if took > out.longest then
    out := { out with longest := took, longestTx := t }
  return out

/-- µs as ms, to a tenth. -/
def msOf (us : UInt64) : String := Fmt.tenths (us / 100)

def keyText (key : ByteArray) : String := if key.size == 32 then Base58.encode key else "-"

/-- The `timing` line that splits a block's `accounts read` (`us`, its phases: `Phase`). -/
def Reads.line (r : Reads) (slot : UInt64) (us : Array UInt64) : String :=
  s!"timing: slot {slot}: accounts read: plan {msOf (Phase.at_ us Phase.plan)} ms, sending {msOf (Phase.at_ us Phase.send)} ms " ++
  s!"(accounts looked up {msOf r.lookups} ms; {r.loads} programs loaded here in {msOf r.loadUs} ms, the slowest {msOf r.loadMost} ms: " ++
  s!"{keyText r.loadKey}, {r.loadBytes} bytes), waiting {msOf (Phase.at_ us Phase.wait)} ms (of it the footer worked out ahead " ++
  s!"{msOf r.footerUs} ms, the next block {msOf r.aheadUs} ms), read here {msOf (Phase.at_ us Phase.load)} ms; on the workers: " ++
  s!"{r.workerLoads} programs loaded in {msOf r.workerLoadUs} ms (the largest {keyText r.workerKey}, {r.workerBytes} bytes), " ++
  s!"machine code grew in {r.cold} transactions taking {msOf r.coldUs} ms (most {keyText r.grewKey}, {r.grew} bytes; " ++
  s!"{r.grewAll} bytes in all, about {msOf (r.grewAll * translateNs / 1000)} ms translating them), " ++
  s!"the longest transaction {msOf r.longest} ms (#{r.longestTx}); every program forgotten {r.forgets} times (last by {keyText r.forgetKey}), {r.evicted} forgotten for the bound"

/-- With `--timing`, what a block waited on, to tell one long transaction or one long chain of transactions apart
from the workers themselves (`step`; its `timing` line, `Slowest.line`): the longest transaction (µs, which, the
program of its first instruction that is not the compute budget's, its first signature), and the longest chain
of transactions that wait one on another (`Parallel.plan`'s), by the time each took (µs, how many, the last).
A transaction's time is a worker's, as its answer says (`Parallel.tookOf`), or here the time it ran. Only
clocks are read: nothing is decided by them. -/
structure Slowest where
  us : UInt64
  tx : Nat
  program : ByteArray
  signature : ByteArray
  chainUs : UInt64
  chainTxs : UInt64
  chainLast : Nat

def Slowest.none : Slowest := ⟨0, 0, ByteArray.empty, ByteArray.empty, 0, 0, 0⟩

/-- The program of `tx`'s first instruction that is not the compute budget's (else of its first; empty if none). -/
def programOf (tx : Tx.Transaction) : ByteArray := Id.run do
  let keys := tx.message.keys
  let mut first := ByteArray.empty
  for i in tx.message.instructions do
    let p := if h : i.program < keys.size then keys[i.program] else ByteArray.empty
    if first.size == 0 then
      first := p
    if p != Sbpf.computeBudgetProgram then
      return p
  return first

/-- `s` with transaction `t` (`tx`), which took `took` µs, noted. -/
def Slowest.note (s : Slowest) (tx : Tx.Transaction) (t : Nat) (took : UInt64) : Slowest :=
  if took > s.us || s.signature.size == 0 then
    { s with us := took, tx := t, program := programOf tx,
             signature := if h : 0 < tx.signatures.size then tx.signatures[0] else ByteArray.empty }
  else s

/-- The `timing` line: `s`, against the `ms` from the block's new bank to its last answer. -/
def Slowest.line (s : Slowest) (slot : UInt64) (ms : UInt64) (chains : Bool) : String :=
  let chain := if chains then
      s!"; the longest chain of transactions that wait one on another took {msOf s.chainUs} ms ({s.chainTxs} transactions, the last #{s.chainLast})"
    else ""
  s!"timing: slot {slot}: the longest transaction {msOf s.us} ms (#{s.tx}, program {keyText s.program}, " ++
  s!"signature {if s.signature.size == 0 then "-" else Base58.encode s.signature}){chain}; {ms} ms from the new bank to the last transaction"

/-- The longest chain of transactions that wait one on another ending with transaction `t` (its µs and how many),
from those of the transactions it waits for (`deps`) and its own `took`, set into `chainUs` and `chainTxs`. -/
def chainThrough (chainUs : Array UInt64) (chainTxs : Array UInt64) (deps : Array Nat) (t : Nat) (took : UInt64) :
    Array UInt64 × Array UInt64 × UInt64 × UInt64 := Id.run do
  let mut before : UInt64 := 0
  let mut beforeTxs : UInt64 := 0
  for d in deps do
    if h : d < chainUs.size ∧ d < chainTxs.size then
      if chainUs[d] > before || (chainUs[d] == before && chainTxs[d] > beforeTxs) then
        before := chainUs[d]
        beforeTxs := chainTxs[d]
  let mine := before + took
  let us := if h : t < chainUs.size then chainUs.set t mine h else chainUs
  let txs := if h : t < chainTxs.size then chainTxs.set t (beforeTxs + 1) h else chainTxs
  return (us, txs, mine, beforeTxs + 1)

/-- With workers and `--critical-path`, where a block's time went along its critical path (`step`; its `timing`
line, `CritPath.line`). For each transaction, the times (`Sys.nowUs`, the same clock in every process) it was
chosen and its accounts gathered (`gat`), sent (`snt`), begun and finished on its worker (`beg`, `fin`, by its
answer), its answer read from the worker's ring (`hrd`), taken in (`tkn`) and kept (`kpt`), and the one sent to
the same worker just before it while that worker still had it in hand (`prevW`; `Parallel.idle` if none);
the bytes and messages sent; and the spans in which `step`'s loop waited for an answer (`idle`, pairs of
times), less those in which it worked meanwhile (`busy`: the footer, the next block). Only clocks are read:
nothing is decided by them. -/
structure CritPath where
  on : Bool
  start : UInt64
  gat : Array UInt64
  snt : Array UInt64
  beg : Array UInt64
  fin : Array UInt64
  hrd : Array UInt64
  tkn : Array UInt64
  kpt : Array UInt64
  prevW : Array Nat
  /-- by its answer (`Parallel.loadsOf`): the µs its worker took registering programs, and its whole time if
  machine code grew in it (translated as it first ran) -/
  loadUs : Array UInt64
  coldUs : Array UInt64
  bytes : UInt64
  msgs : UInt64
  idle : Array UInt64
  busy : Array UInt64

def CritPath.none : CritPath :=
  ⟨false, 0, Array.emptyWithCapacity 0, Array.emptyWithCapacity 0, Array.emptyWithCapacity 0, Array.emptyWithCapacity 0,
    Array.emptyWithCapacity 0, Array.emptyWithCapacity 0, Array.emptyWithCapacity 0, Array.emptyWithCapacity 0,
    Array.emptyWithCapacity 0, Array.emptyWithCapacity 0, 0, 0, Array.emptyWithCapacity 0, Array.emptyWithCapacity 0⟩

/-- For a block of `n` transactions whose loop began at `start`. -/
def CritPath.create (n : Nat) (start : UInt64) : CritPath :=
  let z : Array UInt64 := Array.replicate n 0
  ⟨true, start, z, z, z, z, z, z, z, Array.replicate n Parallel.idle, z, z, 0, 0, Array.emptyWithCapacity 256,
    Array.emptyWithCapacity 64⟩

def CritPath.setAt (xs : Array UInt64) (k : Nat) (v : UInt64) : Array UInt64 :=
  if h : k < xs.size then xs.set k v h else xs

def CritPath.valAt (xs : Array UInt64) (k : Nat) : UInt64 := if h : k < xs.size then xs[k] else 0

/-- Transaction `u` gathered from `gathered`, sent at `sent` in a message of `bytes`, behind `prev` on its worker. -/
def CritPath.sent (cp : CritPath) (u : Nat) (gathered sent bytes : UInt64) (prev : Nat) : CritPath :=
  if !cp.on then cp else
  { cp with gat := CritPath.setAt cp.gat u gathered, snt := CritPath.setAt cp.snt u sent,
            prevW := if h : u < cp.prevW.size then cp.prevW.set u prev h else cp.prevW,
            bytes := cp.bytes + bytes, msgs := cp.msgs + 1 }

/-- Transaction `v`'s answer read from its worker's ring at `at_`. -/
def CritPath.heard (cp : CritPath) (v : Nat) (at_ : UInt64) : CritPath :=
  if !cp.on then cp else { cp with hrd := CritPath.setAt cp.hrd v at_ }

/-- Transaction `t` taken in at `at_` (its answer, or to run here). -/
def CritPath.taken (cp : CritPath) (t : Nat) (at_ : UInt64) : CritPath :=
  if !cp.on then cp else { cp with tkn := CritPath.setAt cp.tkn t at_ }

/-- Transaction `t`'s worker times, by its answer `b` (`Parallel.timesOf`, `Parallel.tookOf`). -/
def CritPath.answered (cp : CritPath) (t : Nat) (b : ByteArray) : CritPath := Id.run do
  if !cp.on then
    return cp
  let (_, _, began) := Parallel.timesOf b
  if began == 0 then
    return cp
  let l := Parallel.loadsOf b
  return { cp with beg := CritPath.setAt cp.beg t began, fin := CritPath.setAt cp.fin t (began + Parallel.tookOf b),
                   loadUs := CritPath.setAt cp.loadUs t l.us, coldUs := CritPath.setAt cp.coldUs t l.coldUs }

/-- Transaction `t` kept at `at_`. -/
def CritPath.kept (cp : CritPath) (t : Nat) (at_ : UInt64) : CritPath :=
  if !cp.on then cp else { cp with kpt := CritPath.setAt cp.kpt t at_ }

/-- The loop waited for an answer from `a` to `b`. -/
def CritPath.waited (cp : CritPath) (a b : UInt64) : CritPath :=
  if !cp.on || b <= a then cp else { cp with idle := (cp.idle.push a).push b }

/-- It worked from `a` to `b` while waiting (the footer, the next block). -/
def CritPath.worked (cp : CritPath) (a b : UInt64) : CritPath :=
  if !cp.on || b <= a then cp else { cp with busy := (cp.busy.push a).push b }

/-- How much of `[a, b]` the spans `xs` (pairs) cover. -/
def CritPath.overlap (xs : Array UInt64) (a b : UInt64) : UInt64 := Id.run do
  let mut t : UInt64 := 0
  for k in [0:xs.size / 2] do
    let x := CritPath.valAt xs (2 * k)
    let y := CritPath.valAt xs (2 * k + 1)
    let lo := max x a
    let hi := min y b
    if hi > lo then
      t := t + (hi - lo)
  return t

/-- Of `[a, b]`, the time the loop waited and did nothing else. -/
def CritPath.idleIn (cp : CritPath) (a b : UInt64) : UInt64 :=
  if b <= a then 0 else
  let w := CritPath.overlap cp.idle a b
  let x := CritPath.overlap cp.busy a b
  if w >= x then w - x else 0

def CritPath.gap (a b : UInt64) : UInt64 := if b >= a then b - a else 0

/-- The `timing` line of block `slot`: from the last transaction kept, back to the loop's start, following at
each step what it waited on, and the time split into (µs):
- `worker`: on the workers, by their clocks (from taking a message to sending the answer); of it, registering
  programs, and the whole of the transactions in which machine code grew (`Parallel.Loads`);
- `after previous`: a worker from finishing the one before it in hand to beginning this one;
- `to start`: from being sent to its worker beginning it (the worker waking, or still busy unseen);
- `unread idle`/`unread busy`: an answer in its ring not read yet, the loop waiting (looking, or asleep) or
  busy (sending, keeping, working ahead);
- `behind answers`: read, while answers read before it were taken in;
- `keep`: taken in and kept (and run here, for one that was not sent);
- `send`: its accounts gathered and its message written;
- `chosen idle`/`chosen busy`: free to go (or to follow on its worker) but not chosen yet, the loop waiting
  (no worker with room) or busy.
How many on the path, those reached through a keep (`via main`), sent ahead behind one (`sent ahead`) or after
one on the same worker (`on worker`; of these, those after one it did not wait for, and their workers' time). Then the bounds: the longest chain by the workers' times (`deps`), all the
workers' time over the `workers` that run transactions, the messages and bytes sent, and the loop's wait. -/
def CritPath.line (cp : CritPath) (slot : UInt64) (deps : Array (Array Nat)) (workers : Nat) (waited : UInt64) : String := Id.run do
  let n := cp.kpt.size
  -- the last kept
  let mut last := n
  let mut lastK : UInt64 := 0
  for k in [0:n] do
    let v := CritPath.valAt cp.kpt k
    if v > lastK then
      lastK := v
      last := k
  if last == n then
    return s!"timing: slot {slot}: critical path: none"
  let mut worker : UInt64 := 0
  let mut afterPrev : UInt64 := 0
  let mut toStart : UInt64 := 0
  let mut unreadIdle : UInt64 := 0
  let mut unreadBusy : UInt64 := 0
  let mut behind : UInt64 := 0
  let mut keep : UInt64 := 0
  let mut send : UInt64 := 0
  let mut chosenIdle : UInt64 := 0
  let mut chosenBusy : UInt64 := 0
  let mut links : UInt64 := 1
  let mut viaMain : UInt64 := 0
  let mut ahead : UInt64 := 0
  let mut onWorker : UInt64 := 0
  let mut unrelated : UInt64 := 0
  let mut loads : UInt64 := 0
  let mut cold : UInt64 := 0
  let mut unrelatedUs : UInt64 := 0
  -- (mode 0: at the node's keep; 1: at its beginning on the worker; 2: at its sending; 3: at when it was chosen
  -- (`pt`), or taken in, for one run here)
  let mut node := last
  let mut mode : Nat := 0
  let mut pt : UInt64 := lastK
  for _ in [0:4 * n + 8] do
    if mode == 0 then
      let t := CritPath.valAt cp.tkn node
      keep := keep + CritPath.gap t pt
      pt := min t pt
      let b := CritPath.valAt cp.beg node
      if b == 0 then
        mode := 3
      else
        let h := CritPath.valAt cp.hrd node
        let f := CritPath.valAt cp.fin node
        behind := behind + CritPath.gap h pt
        let h2 := min h pt
        let i := cp.idleIn f h2
        let u := CritPath.gap f h2
        unreadIdle := unreadIdle + min i u
        unreadBusy := unreadBusy + (u - min i u)
        worker := worker + CritPath.gap b (min f h2)
        loads := loads + CritPath.valAt cp.loadUs node
        cold := cold + CritPath.valAt cp.coldUs node
        pt := min b (min f h2)
        mode := 1
    else if mode == 1 then
      let s := CritPath.valAt cp.snt node
      let p := if h : node < cp.prevW.size then cp.prevW[node] else Parallel.idle
      let pf := CritPath.valAt cp.fin p
      if p < n && pf > s && pf <= pt && CritPath.valAt cp.beg p != 0 then
        afterPrev := afterPrev + CritPath.gap pf pt
        let pb := CritPath.valAt cp.beg p
        worker := worker + CritPath.gap pb pf
        loads := loads + CritPath.valAt cp.loadUs p
        cold := cold + CritPath.valAt cp.coldUs p
        -- (one it did not wait for, ahead of it on its worker)
        if !Parallel.waitsOn deps node p then
          unrelated := unrelated + 1
          unrelatedUs := unrelatedUs + CritPath.gap pb pf
        pt := min pb pf
        node := p
        links := links + 1
        onWorker := onWorker + 1
      else
        toStart := toStart + CritPath.gap s pt
        pt := min s pt
        mode := 2
    else if mode == 2 then
      let g := CritPath.valAt cp.gat node
      send := send + CritPath.gap g pt
      pt := min g pt
      mode := 3
    else
      -- what it was free to go after: the latest of those it waits for, kept (or, not kept yet, sent)
      let mut r := cp.start
      let mut by_ := n
      let mut kind : Nat := 0
      for d in (if h : node < deps.size then deps[node] else Array.emptyWithCapacity 0) do
        let k := CritPath.valAt cp.kpt d
        let e := if k != 0 && k <= pt then k else CritPath.valAt cp.snt d
        if e != 0 && e <= pt && e >= r then
          r := e
          by_ := d
          kind := if k != 0 && k <= pt then 1 else 2
      let i := cp.idleIn r pt
      let u := CritPath.gap r pt
      chosenIdle := chosenIdle + min i u
      chosenBusy := chosenBusy + (u - min i u)
      pt := min r pt
      if kind == 0 then
        break
      node := by_
      links := links + 1
      if kind == 1 then
        viaMain := viaMain + 1
        mode := 0
      else
        ahead := ahead + 1
        mode := 2
  -- the bounds: the longest chain by the workers' times (one run here: its keep), and all of it
  let mut chain : Array UInt64 := Array.replicate n 0
  let mut longest : UInt64 := 0
  let mut all : UInt64 := 0
  for k in [0:n] do
    let b := CritPath.valAt cp.beg k
    let took := if b != 0 then CritPath.gap b (CritPath.valAt cp.fin k)
      else CritPath.gap (CritPath.valAt cp.tkn k) (CritPath.valAt cp.kpt k)
    all := all + took
    let mut before : UInt64 := 0
    for d in (if h : k < deps.size then deps[k] else Array.emptyWithCapacity 0) do
      let c := CritPath.valAt chain d
      if c > before then
        before := c
    chain := CritPath.setAt chain k (before + took)
    longest := max longest (before + took)
  let span := CritPath.gap cp.start lastK
  let counted := worker + afterPrev + toStart + unreadIdle + unreadBusy + behind + keep + send + chosenIdle + chosenBusy
  return s!"timing: slot {slot}: critical path: {span} us over {links} transactions ({viaMain} via main, {ahead} sent ahead, {onWorker} on worker, of them {unrelated} it did not wait for, {unrelatedUs} us): " ++
    s!"worker {worker} (of it registering programs {loads}, in transactions whose machine code grew {cold}), after previous {afterPrev}, to start {toStart}, unread idle {unreadIdle}, unread busy {unreadBusy}, " ++
    s!"behind answers {behind}, keep {keep}, send {send}, chosen idle {chosenIdle}, chosen busy {chosenBusy}, other {CritPath.gap counted span}, over {CritPath.gap span counted}; " ++
    s!"longest chain by workers' time {longest} us, all {all} us over {workers} workers {if workers == 0 then 0 else all / workers.toUInt64} us; " ++
    s!"sent {cp.msgs} messages, {cp.bytes} bytes; waited {waited} us"

/-- The major page faults of processes `pids` so far, in all (`Sys.majorFaultsOf`): the workers', read once an
interval, as they do not say it themselves. -/
def faultsOf (pids : Array UInt64) : IO UInt64 := do
  let mut t : UInt64 := 0
  for pid in pids do
    t := t + (← Sys.majorFaultsOf pid)
  return t

/-- With --live, what asking the fetchers for missing blocks came to over an interval, as seen from here:
when a slot was first asked of a fetcher (`asked`), and when its block was first found in the directory.
Only seen, not decided by: what is asked, and when, is as without it. -/
structure Fetch where
  /-- slots asked of a fetcher for the first time -/
  asked : UInt64 := 0
  /-- slots asked again (their block not found since they were first asked) -/
  again : UInt64 := 0
  /-- blocks found in the directory that had been asked for -/
  arrived : UInt64 := 0
  /-- blocks found that had not been asked for: the node's, as it received them (or there at the start) -/
  unasked : UInt64 := 0
  /-- of each block found that had been asked for, the milliseconds from first asked to found (the first 512) -/
  waits : Array UInt64 := Array.emptyWithCapacity 512
  deriving Inhabited

namespace Fetch

/-- The least of `xs` with at least half of them at or below it (0 if there are none). -/
def median (xs : Array UInt64) : UInt64 := Id.run do
  let mut best : UInt64 := 0
  let mut found := false
  for v in xs do
    let mut below : UInt64 := 0
    for w in xs do
      if w <= v then
        below := below + 1
    if 2 * below >= xs.size.toUInt64 && (!found || v < best) then
      best := v
      found := true
  return best

def most (xs : Array UInt64) : UInt64 := Id.run do
  let mut m : UInt64 := 0
  for v in xs do
    if v > m then
      m := v
  return m

/-- `f` with a block found for a slot: `wasAsked` if it had been asked for, `ms` after it first was. -/
def found (f : Fetch) (wasAsked : Bool) (ms : UInt64) : Fetch :=
  if !wasAsked then { f with unasked := f.unasked + 1 }
  else { f with arrived := f.arrived + 1, waits := if f.waits.size < 512 then f.waits.push ms else f.waits }

/-- What is so at an interval's end, beside what `Fetch` counted over it. -/
structure Now where
  /-- fetchers started, and those with a slot asked of them whose block has not been found yet -/
  fetchers : UInt64
  busy : UInt64
  /-- slots asked whose block has not been found yet (past the last final slot), and how long ago the oldest
  of them was first asked (ms) -/
  outstanding : UInt64
  oldestMs : UInt64
  /-- blocks held, found in the directory past the last final slot, and of them those not executed yet -/
  held : UInt64
  unexecuted : UInt64

/-- What is so at `nowMs` of the slots asked (`askSlot`, each first asked at `askFirst`'s), past `finalSlot`, of
the `fetchers` (`busy` of them with a slot in hand), and of the blocks held; and `askSlot` without the slots
now past `finalSlot`, which are no longer waited for. -/
def sample (askSlot askFirst : Vector UInt64 4096) (finalSlot nowMs fetchers busy : UInt64) (waiting : Array Waiting) :
    Now × Vector UInt64 4096 := Id.run do
  let mut slots := askSlot
  let mut outstanding : UInt64 := 0
  let mut oldest : UInt64 := 0
  for hk : k in [0:4096] do
    let sl := slots[k]'hk.upper
    if sl != 0 then
      if sl <= finalSlot then
        slots := slots.set k 0 hk.upper
      else
        outstanding := outstanding + 1
        let first := askFirst[k]'hk.upper
        oldest := max oldest (if nowMs >= first then nowMs - first else 0)
  let mut unexecuted : UInt64 := 0
  for w in waiting do
    if !w.executed then
      unexecuted := unexecuted + 1
  return (⟨fetchers, busy, outstanding, oldest, waiting.size.toUInt64, unexecuted⟩, slots)

def json (f : Fetch) (n : Now) : String :=
  s!"\{\"asked\": {f.asked}, \"again\": {f.again}, \"arrived\": {f.arrived}, \"unasked\": {f.unasked}, \"waitMedianMs\": {median f.waits}, \"waitMaxMs\": {most f.waits}, \"fetchers\": {n.fetchers}, \"busy\": {n.busy}, \"outstanding\": {n.outstanding}, \"oldestMs\": {n.oldestMs}, \"held\": {n.held}, \"unexecuted\": {n.unexecuted}}"

def line (f : Fetch) (n : Now) : String :=
  s!"fetch        {f.asked} slots asked, {f.again} again; {f.arrived} blocks came as asked (from asked to found: median {median f.waits} ms, at most {most f.waits} ms), {f.unasked} unasked (the node's); fetchers waited on {n.busy} of {n.fetchers}, {n.outstanding} slots still to come, the oldest asked {n.oldestMs} ms ago; {n.held} blocks held past the final slot, {n.unexecuted} not executed yet"

end Fetch

/-- Inflation as the features turned on after slot `since` leave it (`Features.inflation`). -/
def inflationAfter (m : Snapshot.Manifest) (slots0 : Array UInt64) (since : UInt64) : ByteArray := Id.run do
  let mut slots : Array UInt64 := Array.emptyWithCapacity slots0.size
  for s in slots0 do
    slots := slots.push (if s == Features.off || s <= since then Features.off else s)
  let at_ := Features.slotOf slots Features.doubleDisinflation
  let at_ := if at_ == Features.off then 0 else at_
  return Features.inflation m.inflation slots (Epoch.years m.regimes m.inflationFrom ((scheduleOf m).firstSlot (epochOf m at_)))

/-- The features' accounts, in the order of `Features.keys`. -/
def featureAccounts (w : World) : IO (Array Sbpf.Account) := do
  let mut out : Array Sbpf.Account := Array.emptyWithCapacity Features.keys.size
  for key in Features.keys do
    out := out.push (← w.get key)
  return out

/-- The accounts of the features this client has no rules for (`Features.later`), in their order. -/
def laterAccounts (w : World) : IO (Array Sbpf.Account) := do
  let mut out : Array Sbpf.Account := Array.emptyWithCapacity Features.laterKeys.size
  for key in Features.laterKeys do
    out := out.push (← w.get key)
  return out

/-- When each of the features `keys` was turned on, by its account, if it was. -/
def activationsOf (w : World) (keys : Array ByteArray) : IO (Array (Option UInt64)) := do
  let mut out : Array (Option UInt64) := Array.emptyWithCapacity keys.size
  for key in keys do
    out := out.push (Features.activatedAt (← w.get key))
  return out

/-- When each slot-time feature (`SlotTime.reductions`) was turned on, by its account, if it was. -/
def slotTimeActivations (w : World) : IO (Array (Option UInt64)) :=
  activationsOf w SlotTime.keys

/-- How long slots last, by the genesis's slots, the manifest and the slot-time features as `w` has them
(`SlotTime.restored`). -/
def slotRegimes (genesis : SlotTime.Regime) (w : World) (m : Snapshot.Manifest) : IO (Array SlotTime.Regime) := do
  return SlotTime.restored genesis m.nsPerSlot m.perYear m.slot (← slotTimeActivations w) m.slotsPerEpoch m.firstNormalEpoch m.firstNormalSlot

/-- The slot inflation's years are counted from, by the features as `w` has them (`Epoch.inflationFrom`). -/
def inflationFromIn (w : World) (m : Snapshot.Manifest) : IO UInt64 := do
  let start := Features.inflationStart (← activationsOf w Features.inflationKeys)
  return Epoch.inflationFrom start m.slotsPerEpoch m.firstNormalEpoch m.firstNormalSlot

/-- Whether `blockhash` is among the `recent` ones (32 bytes each). -/
def knownIn (recent blockhash : ByteArray) : Bool := Id.run do
  for k in [0:recent.size / 32] do
    if Wire.eqAt recent (32 * k) blockhash 0 32 then
      return true
  return false

/-- A transaction's accounts as it runs: those it names, those it takes from address tables (and the tables
first), and the code of its programs, if the machine has not registered them (`all`: in any case). Returns
the accounts read from the logs or the snapshot (for the caller to keep with the world: changing the
world here would copy what it holds), the addresses, the accounts, how many tables come first, and
whether the transaction names a recent blockhash (else it must be a nonce's). -/
def gather (world : World) (machine : Sbpf.Machine) (latest recent : ByteArray) (tx : Tx.Transaction) (all : Bool) :
    IO (Array Sbpf.Account × Array ByteArray × Array Sbpf.Account × Nat × Bool) := do
  let msg := tx.message
  let mut fresh : Array Sbpf.Account := Array.emptyWithCapacity 4
  let mut keys := msg.keys
  let mut accounts : Array Sbpf.Account := Array.emptyWithCapacity (keys.size + 16)
  for pass in [0:2] do
    for l in msg.lookups do
      let table ← world.get l.table
      if pass == 0 then
        accounts := accounts.push table
      for index in (if pass == 0 then l.writable else l.readonly) do
        let at_ := 56 + 32 * index.toNat
        if at_ + 32 <= table.data.size then
          keys := keys.push (table.data.extract at_ (at_ + 32))
  let named := accounts.size
  for key in keys do
    match world.recent key with
    | some a => accounts := accounts.push a
    | none =>
      let a ← world.stored key
      fresh := fresh.push a
      accounts := accounts.push a
  let fetched := accounts
  for hk : k in [named:fetched.size] do
    let a := fetched[k]'hk.upper
    -- (unless the transaction names that account itself, as one closing the program does)
    if a.owner == Sbpf.loaderId && Sbpf.loaderKind a == 2 && (all || !(Bank.hasProgram ⟨machine, #[], latest, 5000⟩ a.key))
        && keyIndex keys (a.data.extract 4 36) == Sbpf.notFound then
      accounts := accounts.push (← world.get (a.data.extract 4 36))
  return (fresh, keys, accounts, named, knownIn recent msg.blockhash)

/-- The accounts a transaction uses, and whether it may write each, as far as which transactions must wait
for which (`Parallel.plan`): its addresses, those of its tables' that it takes and the tables themselves,
writable as the message says less what the runtime makes read-only (the programs it calls, unless it names
the upgradeable loader, and reserved addresses). -/
def usesOf (world : World) (tx : Tx.Transaction) : IO (Array ByteArray × Array (ByteArray × Bool)) := do
  let msg := tx.message
  let mut keys := msg.keys
  let mut writable : Array Bool := Array.emptyWithCapacity (keys.size + 8)
  for i in [0:keys.size] do
    writable := writable.push (if i < msg.signers then i < msg.signers - msg.readonlySigned else i < keys.size - msg.readonlyUnsigned)
  let mut uses : Array (ByteArray × Bool) := Array.emptyWithCapacity (keys.size + 8)
  for pass in [0:2] do
    for l in msg.lookups do
      let table ← world.get l.table
      if pass == 0 then
        uses := uses.push (l.table, false)
      for index in (if pass == 0 then l.writable else l.readonly) do
        let at_ := 56 + 32 * index.toNat
        if at_ + 32 <= table.data.size then
          keys := keys.push (table.data.extract at_ (at_ + 32))
          writable := writable.push (pass == 0)
  let mut loaderPresent := false
  for key in keys do
    if key == Sbpf.loaderId then
      loaderPresent := true
  for ix in msg.instructions do
    if h : !loaderPresent ∧ ix.program < writable.size then
      writable := writable.set ix.program false h.2
  for hk : k in [0:keys.size] do
    uses := uses.push (keys[k], Bank.writableAt writable k && !(Bank.reserved keys[k]))
  return (keys, uses)

/-- `usesOf` for each of `txs`: their addresses, and their uses. -/
def usesAll (world : World) (txs : Array Tx.Transaction) : IO (Array (Array ByteArray) × Array (Array (ByteArray × Bool))) := do
  let mut keys : Array (Array ByteArray) := Array.emptyWithCapacity txs.size
  let mut uses : Array (Array (ByteArray × Bool)) := Array.emptyWithCapacity txs.size
  for tx in txs do
    let (k, u) ← usesOf world tx
    keys := keys.push k
    uses := uses.push u
  return (keys, uses)

/-! ## What the block before stood in the way of (`--conflicts`)

Whether a block's transactions could have started before the block before it ended (R4, cross-slot
speculation): each transaction that uses an account the block before changed (`Conflicts.of`) could not, nor
one that waits in its own block on such a transaction (by Solana's locks: one of the two writes an address
both use); the rest could. Only counted, and said in a `conflicts` line: nothing is run differently. What a
transaction uses is as `usesOf` has it, its address tables read as the block's start finds them. A program's
call for a sysvar (`sol_get_clock_sysvar` and the like) names no account and is not counted: those the new
bank writes (the clock) follow from the slot alone, and the recent slot hashes, from the block before's bank
hash, can only be read as an account. -/

/-- What `Conflicts.of` counted of a block's transactions against what the block before changed. -/
structure Conflicts where
  /-- transactions that use an account the block before changed -/
  direct : UInt64
  /-- of them, by which of those accounts: a vote account; another (no vote account); only the fee payer;
  only sysvars (the fee payer not among them) -/
  votes : UInt64
  others : UInt64
  payers : UInt64
  sysvars : UInt64
  /-- of them, those that only read what it changed -/
  readOnly : UInt64
  /-- transactions that use none, but wait in the block on one that does, or on one that waits so -/
  behind : UInt64
  /-- for each transaction: 1 if it could have started before the block before ended -/
  free : Array UInt64

/-- What the block before changed (`changed`, linked in `changedSlots`: `Chain.changed`) stood in the way of,
of `txs` using `uses` (`usesOf`): see `Conflicts`. -/
def Conflicts.of (changedSlots : Array UInt64) (changed : Array Sbpf.Account) (txs : Array Tx.Transaction)
    (uses : Array (Array (ByteArray × Bool))) : Conflicts := Id.run do
  let mut all : UInt64 := 0
  for u in uses do
    all := all + u.size.toUInt64
  -- (the addresses those in the way write, and those they only read: `Sbpf.keyAt` tables, never more than half full)
  let mut wSlots : Array UInt64 := Array.replicate (2 * all + 16).toNat 0
  let mut wKeys : Array ByteArray := Array.emptyWithCapacity all.toNat
  let mut rSlots : Array UInt64 := Array.replicate (2 * all + 16).toNat 0
  let mut rKeys : Array ByteArray := Array.emptyWithCapacity all.toNat
  let mut direct : UInt64 := 0
  let mut votes : UInt64 := 0
  let mut others : UInt64 := 0
  let mut payers : UInt64 := 0
  let mut sysvars : UInt64 := 0
  let mut readOnly : UInt64 := 0
  let mut behind : UInt64 := 0
  let mut free : Array UInt64 := Array.emptyWithCapacity uses.size
  for ht : t in [0:min txs.size uses.size] do
    have : t < min txs.size uses.size := ht.upper
    let tx := txs[t]'(by omega)
    let u := uses[t]'(by omega)
    let payer := if h : 0 < tx.message.keys.size then tx.message.keys[0]'h else ByteArray.empty
    let mut vote := false
    let mut other := false
    let mut paying := false
    let mut sysvar := false
    let mut writes := false
    let mut waits := false
    for kw in u do
      let key := kw.1
      let w := kw.2
      let p := Sbpf.accountAt changedSlots changed key
      if p != Sbpf.notFound then
        let a := Sbpf.accountOf changed p
        if w then
          writes := true
        if a.owner == Sbpf.voteProgram then
          vote := true
        else if a.owner == Sbpf.sysvarOwner then
          sysvar := true
        else if key == payer then
          paying := true
        else
          other := true
      if Sbpf.keyAt wSlots wKeys key != Sbpf.notFound || (w && Sbpf.keyAt rSlots rKeys key != Sbpf.notFound) then
        waits := true
    let isDirect := vote || other || paying || sysvar
    if isDirect then
      direct := direct + 1
      if vote then
        votes := votes + 1
      else if other then
        others := others + 1
      else if paying then
        payers := payers + 1
      else
        sysvars := sysvars + 1
      if !writes then
        readOnly := readOnly + 1
    else if waits then
      behind := behind + 1
    free := free.push (if isDirect || waits then 0 else 1)
    -- (one in the way puts what it uses in the way of those after it)
    if isDirect || waits then
      for kw in u do
        let key := kw.1
        if kw.2 then
          if Sbpf.keyAt wSlots wKeys key == Sbpf.notFound then
            wSlots := Sbpf.keyLink wSlots wKeys key wKeys.size
            wKeys := wKeys.push key
        else if Sbpf.keyAt rSlots rKeys key == Sbpf.notFound then
          rSlots := Sbpf.keyLink rSlots rKeys key rKeys.size
          rKeys := rKeys.push key
  return ⟨direct, votes, others, payers, sysvars, readOnly, behind, free⟩

/-- The `conflicts` line of block `slot` after `parent`: `c` of `count` transactions; `turning` if it is an epoch's
first block. (Only counts: the loop that runs the transactions is left as it is without --conflicts, which does
not even carry the units the free ones used. Their share was measured once, with a build that did: 7.4% of the
compute units on 100 blocks of mainnet, against 10.6% of the transactions.) -/
def Conflicts.line (slot parent : UInt64) (count : Nat) (c : Conflicts) (turning : Bool) : String :=
  let freeCount := count.toUInt64 - c.direct - c.behind
  s!"conflicts: slot {slot} after {parent}: {count} transactions; {c.direct} use what it changed ({c.votes} a vote account, " ++
  s!"{c.others} another account, {c.payers} only their fee payer, {c.sysvars} only sysvars; {c.readOnly} only reading it), " ++
  s!"{c.behind} more wait on those in the block; {freeCount} free" ++
  (if turning then " (an epoch's first block: its turn waits for the block before)" else "")

/-- How many address tables each of `txs` uses. -/
def lookupCounts (txs : Array Tx.Transaction) : Array Nat := Id.run do
  let mut out : Array Nat := Array.emptyWithCapacity txs.size
  for tx in txs do
    out := out.push tx.message.lookups.size
  return out

def sameKeys (a b : Array ByteArray) : Bool := Id.run do
  if a.size != b.size then
    return false
  for hk : k in [0:a.size] do
    if a[k] != (if h : k < b.size then b[k] else ByteArray.empty) then
      return false
  return true

/-- Does a change to this account change a program (its code, or whether it is one)? -/
def changesProgram (a : Sbpf.Account) : Bool :=
  (a.owner == Sbpf.loaderId && (Sbpf.loaderKind a == 2 || Sbpf.loaderKind a == 3)) || a.owner == Bank.loaderV1
    || a.owner == Bank.loaderV2 || a.owner == Bank.loaderV4

/-- How many bytes of programs' translated machine code are kept. -/
def codeBudget : Nat := 268435456

/-- Accounts hashed aside while a block runs, on the last worker (`step`): the batches sent and not yet
answered (from `next` on: each account's place in the block's `touched`, or `Sbpf.notFound` for one of the
footer's vote accounts, and the account as hashed), and those answered (the place, the account, its hash). -/
structure Aside where
  sentIdx : Array (Array Nat)
  sentAcc : Array (Array Sbpf.Account)
  next : Nat
  doneIdx : Array Nat
  doneAcc : Array Sbpf.Account
  doneHash : Array ByteArray

def Aside.empty : Aside := ⟨Array.emptyWithCapacity 64, Array.emptyWithCapacity 64, 0, Array.emptyWithCapacity 2048,
  Array.emptyWithCapacity 2048, Array.emptyWithCapacity 2048⟩

/-- `a` with the answer to its next batch. -/
def Aside.took (a : Aside) (data : ByteArray) : Aside := Id.run do
  -- (taken apart, so that what is added to does not copy: each array is in `a` alone)
  let ⟨sentIdx, sentAcc, next, doneIdx0, doneAcc0, doneHash0⟩ := a
  let idx := if h : next < sentIdx.size then sentIdx[next] else Array.emptyWithCapacity 0
  let acc := if h : next < sentAcc.size then sentAcc[next] else Array.emptyWithCapacity 0
  let mut doneIdx := doneIdx0
  let mut doneAcc := doneAcc0
  let mut doneHash := doneHash0
  for hk : k in [0:min idx.size acc.size] do
    have : k < min idx.size acc.size := hk.upper
    doneIdx := doneIdx.push (idx[k]'(by omega))
    doneAcc := doneAcc.push (acc[k]'(by omega))
    doneHash := doneHash.push (data.extract (2048 * k) (2048 * k + 2048))
  return ⟨sentIdx, sentAcc, (next.toUInt64 + 1).toNat, doneIdx, doneAcc, doneHash⟩

/-- Sends these accounts (with their places) to be hashed, if there is room. -/
def Aside.send (a : Aside) (pool : Array Parallel.Worker) (idx : Array Nat) (accounts : Array Sbpf.Account) : IO Aside := do
  if h : 0 < pool.size then
    if ← Parallel.sendHashInputs pool[pool.size - 1].ask accounts then
      let ⟨sentIdx, sentAcc, next, doneIdx, doneAcc, doneHash⟩ := a
      return ⟨sentIdx.push idx, sentAcc.push accounts, next, doneIdx, doneAcc, doneHash⟩
  return a

/-- Takes an answer if one has come. -/
def Aside.poll (a : Aside) (pool : Array Parallel.Worker) : IO Aside := do
  if h : a.next < a.sentIdx.size ∧ 0 < pool.size then
    match ← pool[pool.size - 1].hear.pop with
    | none => return a
    | some m => return a.took m.data
  return a

/-- Waits for every answer (a worker that has ended stops the executor, in the block of `slot`:
`Parallel.timedOut`). -/
def Aside.drain (a0 : Aside) (pool : Array Parallel.Worker) (stopFile : String) (slot : UInt64) : IO Aside := do
  let mut a := a0
  if h : 0 < pool.size then
    let hear := pool[pool.size - 1].hear
    while a.next < a.sentIdx.size do
      let mut got ← Parallel.spinPop hear 20000
      let mut since : UInt64 := 0
      while got.isNone do
        got ← hear.recv 1000
        if got.isNone then
          since ← Parallel.timedOut pool since stopFile slot
      a := a.took (match got with | some x => x.data | none => ByteArray.empty)
  return a

/-- Whether transaction `t` is the last of its block that may write `key`. -/
def writesLast (last : Array UInt64) (uses : Array (Array (ByteArray × Bool))) (places : Array (Array Nat)) (t : Nat) (key : ByteArray) : Bool := Id.run do
  let mine := if h : t < places.size then places[t] else Array.emptyWithCapacity 0
  let use := if h : t < uses.size then uses[t] else Array.emptyWithCapacity 0
  for hj : j in [0:use.size] do
    if use[j].1 == key then
      let p := if h : j < mine.size then mine[j] else last.size
      if h : p < last.size then
        if last[p] == t.toUInt64 + 1 then
          return true
  return false

/-- The lattice hash moved by what a block changed (`touched`, each as it was, with what it added to the
hash before if that is on record): each account's present state hashed (by the workers of `pool`), unless it
is still exactly as it was hashed while the block went (`aside`); each account's new hash noted in the world.
(And how many were hashed here, at the end.) -/
def latticeMoved (world0 : World) (pool : Array Parallel.Worker) (sum0 : Array UInt64) (touched : Array Sbpf.Account)
    (touchedHashes : Array ByteArray) (aside : Aside) (stopFile : String) (slot : UInt64) (native : UInt64) :
    IO (World × Array UInt64 × Nat) := do
  let doneIdx := aside.doneIdx
  let doneAcc := aside.doneAcc
  let doneHash := aside.doneHash
  let mut world := world0
  let mut earlyAt : Array Nat := Array.replicate touched.size Sbpf.notFound
  -- (those hashed with no place, the footer's vote accounts: found by their address)
  let mut byKeys : Array ByteArray := Array.emptyWithCapacity 1024
  let mut byAt : Array Nat := Array.emptyWithCapacity 1024
  let mut bySlots : Array UInt64 := Array.replicate 4096 0
  for hk : k in [0:doneIdx.size] do
    let i := doneIdx[k]
    if h : i < earlyAt.size then
      earlyAt := earlyAt.set i k h
    else if h2 : k < doneAcc.size then
      bySlots := Leader.keyLinkGrowing bySlots byKeys doneAcc[k].key
      byKeys := byKeys.push doneAcc[k].key
      byAt := byAt.push k
  -- (the accounts as they are now are hashed together: sixteen chunks at a time, whoever's they are)
  let mut nows : Array Sbpf.Account := Array.emptyWithCapacity touched.size
  let mut inputs : Array ByteArray := Array.emptyWithCapacity touched.size
  for hk : k in [0:touched.size] do
    let was := touched[k]
    let now ← world.get was.key
    let e1 := if h : k < earlyAt.size then earlyAt[k] else Sbpf.notFound
    let early1 := if h : e1 < doneAcc.size then (doneAcc[e1]).key == now.key && same doneAcc[e1] now
      && (if h2 : e1 < doneHash.size then doneHash[e1].size == 2048 else false) else false
    let b := if early1 || byKeys.size == 0 then Sbpf.notFound else Sbpf.keyAt bySlots byKeys now.key
    let e2 := if h : b < byAt.size then byAt[b] else Sbpf.notFound
    let early2 := if h : e2 < doneAcc.size then (doneAcc[e2]).key == now.key && same doneAcc[e2] now
      && (if h2 : e2 < doneHash.size then doneHash[e2].size == 2048 else false) else false
    let early := early1 || early2
    if h : k < earlyAt.size then
      earlyAt := earlyAt.set k (if early1 then e1 else if early2 then e2 else Sbpf.notFound) h
    nows := nows.push now
    if now.lamports != 0 && !early then
      inputs := inputs.push (LtHash.accountInput now.lamports now.data now.executable now.owner now.key)
  -- (and what accounts added before, where that is not on record: worked out with the rest)
  let afters := inputs.size
  for hk : k in [0:min touched.size touchedHashes.size] do
    have : k < min touched.size touchedHashes.size := hk.upper
    let was := touched[k]'(by omega)
    if (touchedHashes[k]'(by omega)).size != 2048 && was.lamports != 0 then
      inputs := inputs.push (LtHash.accountInput was.lamports was.data was.executable was.owner was.key)
  let outs ← Parallel.hashAll pool inputs stopFile slot native
  let mut beforeAt : UInt64 := afters.toUInt64
  let mut hashed : UInt64 := 0
  let mut sumFile := LtHash.toFile sum0
  -- (each account touched has its hash beside it, and each that holds lamports its root)
  for hk : k in [0:min touched.size (min nows.size touchedHashes.size)] do
    have : k < min touched.size (min nows.size touchedHashes.size) := hk.upper
    let was := touched[k]'(by omega)
    let now := nows[k]'(by omega)
    let noted := touchedHashes[k]'(by omega)
    -- (what it added before: on record, or among those hashed now, taken out where it lies in `outs`)
    if noted.size != 2048 && was.lamports != 0 then
      sumFile := LtHash.addToFileAt sumFile outs (2048 * beforeAt) true Fast.quick
      beforeAt := beforeAt + 1
    else
      sumFile := LtHash.addToFile sumFile noted true Fast.quick
    let mut after := ByteArray.empty
    let e := if h : k < earlyAt.size then earlyAt[k] else Sbpf.notFound
    if now.lamports != 0 then
      if h : e < doneHash.size then
        after := doneHash[e]
      else
        after := outs.extract (2048 * hashed).toNat (2048 * hashed + 2048).toNat
        hashed := hashed + 1
    sumFile := LtHash.addToFile sumFile after false Fast.quick
    world := world.noteHash now.key after
  return (world, LtHash.ofFile sumFile, inputs.size)

/-! ## The footer's vote accounts

The footer credits the vote accounts its certificates name (`Footer.work`). What it writes depends on the block's
certificates and time, on what the block's start fixed (the manifest, the leader schedule, the epoch), and on the
accounts it reads; on nothing the block's transactions do but through those accounts. So it is worked out while
the transactions are out with the workers, a little at a time, every account read recorded as read (`reads`);
at the block's end each is read again, and what was worked out is gone on from only if every one is still the
same as far as the footer reads it (`Footer.changed`: a vote account's lamports only pass through it, and are
taken as they are now), and else worked out afresh. Both ways it is the same function on the same inputs. -/

/-- The footer's vote accounts as far as worked out: `stage` 0, nothing yet; 1 and 2, the validators of the
reward certificate (2: from `rank` on); 3 and 4, those of the finality certificate; 5, the leader's share; 6, the
bytes of each account, from the `rank`th on (`written`: those that have any); 7, done. Of each pass, the slot it
is about, when it ended (`nanos`), the stake of all, and the epoch's vote rewards (`possible`, `perEpoch`). Every
account read, as read (`reads`); how many of `written` went to be hashed (`sent`). -/
structure Footer where
  stage : Nat
  rank : Nat
  migrationEpoch : UInt64
  rankedOrder : Array Snapshot.Voter
  rankedEpoch : UInt64
  about : UInt64
  nanos : UInt64
  total : UInt64
  possible : UInt64
  perEpoch : UInt64
  voteKeys : Array ByteArray
  voteSlots : Array UInt64
  votes : Array (Sbpf.Account × Alpenglow.VoteState)
  leaderReward : UInt64
  leaderCredited : String
  written : Array Sbpf.Account
  reads : Array Sbpf.Account
  sent : Nat

/-- Nothing worked out yet, with the validators in order as the chain had them (`rankedOrder`, of `rankedEpoch`). -/
def Footer.start (rankedOrder : Array Snapshot.Voter) (rankedEpoch : UInt64) : Footer :=
  ⟨0, 0, 0, rankedOrder, rankedEpoch, 0, 0, 0, 0, 0, Array.emptyWithCapacity 1024, Array.replicate 4096 0,
    Array.emptyWithCapacity 1024, 0, "nobody", Array.emptyWithCapacity 1024, Array.emptyWithCapacity 1024, 0⟩

/-- Whether more is to be worked out. -/
def Footer.pending (f : Footer) : Bool := f.stage < 7

/-- `count` steps more of the footer's vote accounts of block `slot` of `epoch` (`certs`, produced at
`producedAt`), reading accounts in `world`: a step is one account read, credited or written, or a pass begun. -/
def Footer.work (f : Footer) (world : World) (certs : Alpenglow.Certs) (manifest : Snapshot.Manifest) (leaderVotes : ByteArray)
    (slot epoch producedAt : UInt64) (count : Nat) : IO Footer := do
  -- (taken apart, so that what is added to does not copy: each array is in `f` alone)
  let ⟨stage0, rank0, migrationEpoch0, rankedOrder0, rankedEpoch0, about0, nanos0, total0, possible0, perEpoch0, voteKeys0,
    voteSlots0, votes0, leaderReward0, leaderCredited0, written0, reads0, sent⟩ := f
  let mut stage := stage0
  let mut rank := rank0
  let mut migrationEpoch := migrationEpoch0
  let mut rankedOrder := rankedOrder0
  let mut rankedEpoch := rankedEpoch0
  let mut about := about0
  let mut nanos := nanos0
  let mut total := total0
  let mut possible := possible0
  let mut perEpoch := perEpoch0
  let mut voteKeys := voteKeys0
  let mut voteSlots := voteSlots0
  let mut votes := votes0
  let mut leaderReward := leaderReward0
  let mut leaderCredited := leaderCredited0
  let mut written := written0
  let mut reads := reads0
  let mut budget := count
  while budget != 0 && stage < 7 do
    budget := budget - 1
    if stage == 0 then
      let genesis ← world.get genesisCertificate
      reads := reads.push genesis
      migrationEpoch := if genesis.data.size >= 8 && manifest.slotsPerEpoch != 0 then (scheduleOf manifest).epochOf (Wire.u64 genesis.data 0) else 0xFFFFFFFFFFFFFFFE
      stage := 1
    else if stage == 1 || stage == 3 then
      about := if stage == 1 then certs.rewardSlot else certs.finalSlot
      if about == 0 then
        stage := stage + 2
      else
        let stakes := stakesOf manifest ((scheduleOf manifest).epochOf about)
        -- (the validators in order: the same for every block of an epoch)
        if stakes.epoch != rankedEpoch || rankedOrder.size == 0 then
          rankedOrder := Alpenglow.ranks stakes.voters
          rankedEpoch := stakes.epoch
        total := stakes.total
        -- when the slot in question ended, counted back from when this block was produced by the time the slots
        -- after it took (Agave's `calc_slot_timestamp`)
        nanos := producedAt - SlotTime.span manifest.regimes (about + 1) slot
        let inflation ← world.get voteRewardAccount
        reads := reads.push inflation
        possible := 0
        perEpoch := 0
        if Wire.u64 inflation.data 16 == epoch then
          possible := Wire.u64 inflation.data 0
          perEpoch := Wire.u64 inflation.data 8
        else if inflation.data.size >= 49 && Wire.u8 inflation.data 24 == 1 && Wire.u64 inflation.data 41 == epoch then
          possible := Wire.u64 inflation.data 25
          perEpoch := Wire.u64 inflation.data 33
        rank := 0
        stage := stage + 1
    else if stage == 2 || stage == 4 then
      -- (the next validator the certificate names, if any)
      let bits := if stage == 2 then certs.rewardBits else certs.finalBits
      while rank < rankedOrder.size && !(Alpenglow.namedByAny bits rank) do
        rank := rank + 1
      if hr : rank < rankedOrder.size then
        let v := rankedOrder[rank]
        let mut at_ := Sbpf.keyAt voteSlots voteKeys v.vote
        if at_ == Sbpf.notFound then
          let account ← world.get v.vote
          reads := reads.push account
          let parsed := Alpenglow.VoteState.parse account.data
          if account.owner == Bank.voteProgram && parsed.ok then
            at_ := votes.size
            voteSlots := Sbpf.keyLink voteSlots voteKeys v.vote votes.size
            voteKeys := voteKeys.push v.vote
            votes := votes.push (account, parsed)
        if hv : at_ < votes.size then
          let (account, was) := votes[at_]'hv
          let mut st := was
          if stage == 2 then
            st := st.voted about nanos
            let reward := Alpenglow.ratio possible v.stake perEpoch total
            leaderReward := Alpenglow.saturating leaderReward (reward - reward / 2)
            if reward / 2 != 0 then
              st := st.credit migrationEpoch epoch (reward / 2)
          else
            st := (st.rooted about).voted about nanos
          votes := votes.set at_ (account, st) hv
        rank := rank + 1
      else
        stage := stage + 1
    else if stage == 5 then
      -- the leader is credited the other half of every reward
      if certs.rewardSlot != 0 && leaderReward != 0 then
        let leaderVote := LeaderSchedule.leaderAt leaderVotes slot
        let mut at_ := Sbpf.keyAt voteSlots voteKeys leaderVote
        if at_ == Sbpf.notFound && leaderVote.size == 32 then
          let account ← world.get leaderVote
          reads := reads.push account
          let parsed := Alpenglow.VoteState.parse account.data
          if account.owner == Bank.voteProgram && parsed.ok then
            at_ := votes.size
            voteKeys := voteKeys.push leaderVote
            votes := votes.push (account, parsed)
        if hv : at_ < votes.size then
          let (account, st) := votes[at_]'hv
          votes := votes.set at_ (account, st.credit migrationEpoch epoch leaderReward) hv
          leaderCredited := Base58.encode leaderVote
      rank := 0
      stage := 6
    else
      -- (each account as the footer leaves it)
      if hk : rank < votes.size then
        let (account, st) := votes[rank]
        let data := st.bytes
        if data.size != 0 then
          written := written.push { account with data := data }
        rank := rank + 1
      else
        stage := 7
  return ⟨stage, rank, migrationEpoch, rankedOrder, rankedEpoch, about, nanos, total, possible, perEpoch, voteKeys, voteSlots, votes,
    leaderReward, leaderCredited, written, reads, sent⟩

/-- The next sixteen accounts of `f.written` sent to be hashed aside (`Aside.send`, with no place in the block's
changes: `latticeMoved` finds them by their address). If there is no room, none are sent, then or later. -/
def Footer.toAside (f : Footer) (aside : Aside) (pool : Array Parallel.Worker) : IO (Footer × Aside) := do
  let stop := min f.written.size (f.sent + 16)
  let mut idx : Array Nat := Array.emptyWithCapacity 16
  let mut accounts : Array Sbpf.Account := Array.emptyWithCapacity 16
  for hk : k in [f.sent:stop] do
    if h : k < f.written.size then
      idx := idx.push Sbpf.notFound
      accounts := accounts.push f.written[k]
  let before := aside.sentIdx.size
  let after ← aside.send pool idx accounts
  return ({ f with sent := if after.sentIdx.size > before then stop else f.written.size }, after)

/-- `f` with the lamports of the vote account at `key` as `now` has them, where it holds that account (`votes`,
and `written`). -/
def Footer.withLamports (f : Footer) (key : ByteArray) (now : UInt64) : Footer := Id.run do
  let mut votes := f.votes
  for hk : k in [0:f.votes.size] do
    let (a, st) := f.votes[k]
    if h : a.key == key ∧ k < votes.size then
      votes := votes.set k ({ a with lamports := now }, st) h.2
  let mut written := f.written
  for hk : k in [0:f.written.size] do
    let a := f.written[k]
    if h : a.key == key ∧ k < written.size then
      written := written.set k { a with lamports := now } h.2
  return { f with votes := votes, written := written }

/-- `f` as it stands with the accounts as `world` has them now, and the first account it read that is no
longer as it was read in what the footer works out from it (empty if there is none: then `f` is what working
it out afresh now gives). What the footer works out of a vote account is from its owner and data alone: its
lamports pass through to what it writes. So a vote account whose lamports alone changed since it was read (a
transaction paid into it, or a validator withdrew from it) is taken as it is now, lamports and all; any other
change, and any change to the genesis certificate or the vote reward account, is one. -/
def Footer.changed (f : Footer) (world : World) : IO (Footer × ByteArray) := do
  let mut out := f
  for was in f.reads do
    let now ← world.get was.key
    if !(same was now) then
      if was.key == genesisCertificate || was.key == voteRewardAccount || now.owner != was.owner
          || now.executable != was.executable || now.data != was.data then
        return (f, was.key)
      out := out.withLamports was.key now.lamports
  return (out, ByteArray.empty)

/-- What of the account at `key` that the footer `f` read is no longer as it was read, as `world` has it now:
its owner, whether it is executable, its data, its lamports (as many as changed, with ", "). -/
def Footer.howChanged (f : Footer) (world : World) (key : ByteArray) : IO String := do
  let mut out := ""
  for was in f.reads do
    if was.key == key then
      let now ← world.get key
      let mut parts : Array String := Array.emptyWithCapacity 4
      if now.owner != was.owner then
        parts := parts.push "its owner"
      if now.executable != was.executable then
        parts := parts.push "whether it is executable"
      if now.data != was.data then
        parts := parts.push s!"its data ({was.data.size} bytes, now {now.data.size})"
      if now.lamports != was.lamports then
        parts := parts.push "its lamports"
      for hk : k in [0:parts.size] do
        out := if k == 0 then parts[k] else s!"{out}, {parts[k]}"
  return out

/-- Why the footer was not worked out ahead (`step`, for its `timing` line):
- not tried, and why (`notTried`: as a leader, or the certificates the block came with do not do);
- not begun: the footer is worked out only while the block's loop waits for an answer with none there. Of
  the `waits` (each a time the loop waited for an answer, counted once however long it took), `atOnce` found
  one there at its first look, and the rest had a transaction to run here (too large for a worker) first;
  with no wait at all, every answer was in before it was needed, or the transactions ran here;
- or an account it read changed while the block ran (`changed`), and how (`how`, `Footer.howChanged`). -/
def Footer.whyNot (f : Footer) (notTried : String) (waits atOnce : UInt64) (changed : ByteArray) (how : String) : String :=
  if notTried != "" then s!"not tried: {notTried}"
  else if f.stage == 0 then
    if waits == 0 then "not begun: the block's loop never waited for an answer"
    else s!"not begun: of the block's {waits} waits for an answer, {atOnce} found one there at once, {waits - min waits atOnce} had a transaction to run here first"
  else if changed.size == 32 then
    let what := if changed == genesisCertificate then "the genesis certificate"
      else if changed == voteRewardAccount then "the vote reward account" else "a vote account"
    s!"{what} it read changed in the block ({how}), {Base58.encode changed}"
  else "?"

/-! ## Working ahead

While a block's transactions are out with the workers, the executor mostly waits for their answers. It
spends that time (`Ahead.work`, a little at a time, only when no answer is there) on the block expected
next, built on this one: on what that block's start needs of nothing this block does. The status cache's
keys of its transactions and their check against the blocks this block's status cache keeps
(`Leader.repeated`) and, in the first blocks after the snapshot, against the snapshot's; and which
accounts each of its transactions uses and which waits for which (`usesOf`, `Parallel.plan`). The next
`step` takes it only if it is for that very block on that very parent, and only the plan if no address
table it read was changed by this block (`Ahead.check`): a table this block did not change reads the same
before, during and after it. What was not done is done then, as without it. The new bank (the parent's
bank hash in the recent slot hashes, the clock) and everything after are not touched. -/

/-- `Plan.of`, from what `Parallel.plan` gave (`planning`). -/
def Plan.after (planned : Array (Array ByteArray)) (uses : Array (Array (ByteArray × Bool))) (txs : Array Tx.Transaction)
    (planning : Array (Array Nat) × Array (Array Nat) × Array ByteArray × Array UInt64) : Plan :=
  let (deps, places, firsts, writers) := planning
  let writesTable := Parallel.tableWriters uses places (lookupCounts txs) firsts.size
  let (waits, unlocks, free) := Parallel.order deps
  ⟨planned, uses, deps, places, firsts, writers, writesTable, waits, unlocks, free⟩

/-- The plan of the transactions `txs`, from their addresses and uses (`usesAll`). -/
def Plan.of (planned : Array (Array ByteArray)) (uses : Array (Array (ByteArray × Bool))) (txs : Array Tx.Transaction) : Plan :=
  Plan.after planned uses txs (Parallel.plan uses)

/-- The first words of `pairs` (`Leader.keys`), and whether one of them repeats an earlier one of them, as
`Leader.repeated` finds that. -/
def seenOf (pairs : Array (UInt64 × UInt64)) : Set64 × Bool := Id.run do
  let mut size : UInt64 := 16
  while size < 2 * pairs.size.toUInt64 + 16 && size < 0x100000000 do
    size := 2 * size
  let mut seen := Set64.create size.toNat
  for h : t in [0:pairs.size] do
    let (a, b) := pairs[t]
    if seen.contains a then
      if Leader.pairAt pairs a b t < t then
        return (seen, true)
    seen := seen.insert a
  return (seen, false)

/-- Whether one of `pairs` (`seen`: their first words) is in `block` (of a status cache), as `Leader.repeated`
finds that. -/
def repeatsIn (seen : Set64) (pairs : Array (UInt64 × UInt64)) (block : Array UInt64) : Bool := Id.run do
  for h : i in [0:block.size / 2] do
    let a := if hi : 2 * i < block.size then block[2 * i] else 0
    if seen.contains a then
      let b := if hi : 2 * i + 1 < block.size then block[2 * i + 1] else 0
      if Leader.pairAt pairs a b pairs.size < pairs.size then
        return true
  return false

/-- Nothing worked out yet for block `x`, to be built on block `w` (whose parent's chain is `c`): of `c`'s
status cache, the blocks `w`'s will keep (as `step` makes it: the last 150, then `w`'s own). -/
def Ahead.start (x w : Waiting) (c : Chain) : Ahead := Id.run do
  let mut older : Array (Array UInt64) := Array.emptyWithCapacity 151
  for hk : k in [(if c.processed.size >= 151 then c.processed.size - 150 else 0):c.processed.size] do
    older := older.push c.processed[k]
  return { Ahead.none with
    slot := x.slot, id := x.id, parent := w.slot, parentId := w.id, txs := x.block.transactions,
    pairs := Array.emptyWithCapacity x.block.transactions.size, older := older,
    planned := Array.emptyWithCapacity x.block.transactions.size, uses := Array.emptyWithCapacity x.block.transactions.size,
    tables := Array.emptyWithCapacity 64,
    -- (the snapshot's status cache is asked only in the first 151 blocks after it)
    old := c.processed.size >= 150 }

/-- Whether there is more to work out (`snapshot`: the snapshot's status cache). -/
def Ahead.pending (a : Ahead) (snapshot : StatusCache.Cache) : Bool :=
  a.slot != 0 && (!a.done || (snapshot.buckets.size != 0 && !a.old && a.before < a.txs.size))

/-- One small piece more of what is left (`Ahead.pending`), reading address tables in `world`: the keys, eight
transactions at a time; the block's own repeats; one block of the status cache; the uses, two transactions at a
time; the plan, sixteen at a time (`Parallel.Planning`); then what follows from it (`Plan.after`); then the
snapshot's status cache (`snapshot`), eight transactions at a time. -/
def Ahead.work (a : Ahead) (world : World) (snapshot : StatusCache.Cache) : IO Ahead := do
  -- (taken apart, so that what is added to does not copy: each array is in `a` alone)
  let ⟨slot, id, parent, parentId, txs, pairs0, seen0, seenAll, hit0, older, checked, planned0, uses0, tables0, planning0, started,
    plan0, done, before0, old0⟩ := a
  if pairs0.size < txs.size then
    let mut pairs := pairs0
    for hk : k in [pairs0.size:min txs.size (pairs0.size + 8)] do
      pairs := pairs.push (Leader.keys (txs[k]'(Nat.lt_of_lt_of_le hk.upper (Nat.min_le_left _ _))))
    return ⟨slot, id, parent, parentId, txs, pairs, seen0, seenAll, hit0, older, checked, planned0, uses0, tables0, planning0, started,
      plan0, done, before0, old0⟩
  if !seenAll then
    let (seen, hit) := seenOf pairs0
    return ⟨slot, id, parent, parentId, txs, pairs0, seen, true, hit, older, (if hit then older.size else checked), planned0, uses0,
      tables0, planning0, started, plan0, done, before0, old0⟩
  if hc : checked < older.size then
    let hit := repeatsIn seen0 pairs0 older[checked]
    return ⟨slot, id, parent, parentId, txs, pairs0, seen0, seenAll, hit0 || hit, older, (if hit then older.size else checked + 1),
      planned0, uses0, tables0, planning0, started, plan0, done, before0, old0⟩
  if planned0.size < txs.size then
    let mut planned := planned0
    let mut uses := uses0
    let mut tables := tables0
    for hk : k in [planned0.size:min txs.size (planned0.size + 2)] do
      let tx := txs[k]'(Nat.lt_of_lt_of_le hk.upper (Nat.min_le_left _ _))
      let (keys, use) ← usesOf world tx
      planned := planned.push keys
      uses := uses.push use
      for l in tx.message.lookups do
        tables := tables.push l.table
    return ⟨slot, id, parent, parentId, txs, pairs0, seen0, seenAll, hit0, older, checked, planned, uses, tables, planning0, started,
      plan0, done, before0, old0⟩
  if !started then
    return ⟨slot, id, parent, parentId, txs, pairs0, seen0, seenAll, hit0, older, checked, planned0, uses0, tables0,
      Parallel.Planning.start uses0, true, plan0, done, before0, old0⟩
  if !planning0.done then
    return ⟨slot, id, parent, parentId, txs, pairs0, seen0, seenAll, hit0, older, checked, planned0, uses0, tables0,
      planning0.more 16, started, plan0, done, before0, old0⟩
  if !done then
    return ⟨slot, id, parent, parentId, txs, pairs0, seen0, seenAll, hit0, older, checked, planned0, uses0, tables0, planning0, started,
      Plan.after planned0 uses0 txs planning0.result, true, before0, old0⟩
  -- (the snapshot's status cache, eight transactions at a time, up to the first found there)
  let mut before := before0
  let mut old := old0
  for _ in [0:8] do
    if hb : before < txs.size then
      if !old then
        let tx := txs[before]
        if StatusCache.has snapshot tx.message.blockhash (StatusCache.messageHash tx.signed) then
          old := true
        else
          before := before + 1
  return ⟨slot, id, parent, parentId, txs, pairs0, seen0, seenAll, hit0, older, checked, planned0, uses0, tables0, planning0, started,
    plan0, done, before, old⟩

/-- `a` as it stands once its parent has run, having changed `touched` (each account it changed, linked in
`touchedSlots`): without the uses, if an address table they read is among them. -/
def Ahead.check (a : Ahead) (touchedSlots : Array UInt64) (touched : Array Sbpf.Account) : Ahead := Id.run do
  for key in a.tables do
    if Sbpf.accountAt touchedSlots touched key != Sbpf.notFound then
      return { a with
        planned := Array.emptyWithCapacity 0, uses := Array.emptyWithCapacity 0, tables := Array.emptyWithCapacity 0,
        planning := Parallel.Planning.start (Array.emptyWithCapacity 0), started := false, plan := Plan.empty, done := false }
  return a

/-- `Leader.keys` of each of `txs`, those of the first `done.size` being `done` (worked out ahead). -/
def pairsOf (txs : Array Tx.Transaction) (done : Array (UInt64 × UInt64)) : Array (UInt64 × UInt64) := Id.run do
  let mut pairs := done
  for hk : k in [done.size:txs.size] do
    pairs := pairs.push (Leader.keys (txs[k]'hk.upper))
  return pairs

/-- `Leader.repeated cache pairs`, the blocks of `cache` that `a` checked (`Ahead`: nothing if it is `none`) not
checked again. What is found is told as `Leader.repeated` tells it: it is asked whenever anything is found. -/
def repeatedAhead (cache : Array (Array UInt64)) (pairs : Array (UInt64 × UInt64)) (a : Ahead) : String := Id.run do
  let mut clean := false
  -- (`a`'s blocks are the first of `cache`, all but its newest)
  if a.slot != 0 && cache.size == a.older.size + 1 then
    let (seen, repeats) := if a.seenAll then (a.seen, a.hit) else seenOf pairs
    clean := !repeats
    for hk : k in [a.checked:cache.size] do
      if clean && repeatsIn seen pairs (cache[k]'hk.upper) then
        clean := false
  return if clean then "" else Leader.repeated cache pairs

/-- The plan of `txs` (`Plan.of`), from their uses as `world` has them (`usesOf`), as `a` worked it out (`Ahead`:
nothing if it is `none`): all of it, or the uses of the first transactions. -/
def planAhead (world : World) (txs : Array Tx.Transaction) (a : Ahead) : IO Plan := do
  if a.slot != 0 && a.done then
    return a.plan
  if a.slot != 0 && a.started then
    return Plan.after a.planned a.uses txs (a.planning.more txs.size).result
  let mut planned : Array (Array ByteArray) := if a.slot != 0 then a.planned else Array.emptyWithCapacity txs.size
  let mut uses : Array (Array (ByteArray × Bool)) := if a.slot != 0 then a.uses else Array.emptyWithCapacity txs.size
  for hk : k in [planned.size:txs.size] do
    let (keys, use) ← usesOf world (txs[k]'hk.upper)
    planned := planned.push keys
    uses := uses.push use
  return Plan.of planned uses txs

/-- The block of `waiting` expected next on block `w`: the earliest built on it, if one is there. -/
def nextOn (waiting : Array Waiting) (w : Waiting) : Option Waiting := Id.run do
  let mut found : Option Waiting := none
  for x in waiting do
    if x.parent == w.slot && x.block.parentId == w.id && x.slot > w.slot then
      match found with
      | some y => if x.slot < y.slot then found := some x
      | none => found := some x
  return found

-- (the official compiler needs more than its default time for a function this long)
/-- The workers once transaction `missed` was answered by its worker (`onWorker`) that it did not hold an
account it was to hold, and the block is abandoned: what each still has in hand is waited for, so that the next
block starts with nothing left; and the programs sent with `missed` (`registeredWith`), and with any other
answered so (in hand, or come and not taken yet: `arrived`, `answers`), are not registered where it went
(`Parallel.Worker.unregister`), as the worker takes them. -/
def drainMissed (pool : Array Parallel.Worker) (missed : Nat) (onWorker : Array Nat) (registeredWith : Array (Array ByteArray))
    (arrived : Array Nat) (answers : Array ByteArray) (stopFile : String) (slot : UInt64) : IO (Array Parallel.Worker) := do
  let missedOn := if ho : missed < onWorker.size then onWorker[missed] else Parallel.idle
  let mut drained : Array Parallel.Worker := Array.emptyWithCapacity pool.size
  for hw : wi in [0:pool.size] do
    let x := pool[wi]
    let mut y := if wi == missedOn then x.unregister (if hr : missed < registeredWith.size then registeredWith[missed] else Array.emptyWithCapacity 0) else x
    for v in arrived do
      let a := if ha : v < answers.size then answers[v] else ByteArray.empty
      if (if ho : v < onWorker.size then onWorker[v] else Parallel.idle) == wi && a.size != 0 && Wire.u8 a 0 == 2 then
        y := y.unregister (if hr : v < registeredWith.size then registeredWith[v] else Array.emptyWithCapacity 0)
    for v in x.queue do
      let mut got : Option Ipc.Msg := none
      let mut since : UInt64 := 0
      while got.isNone do
        got ← x.hear.recv 1000
        if got.isNone then
          since ← Parallel.timedOut pool since stopFile slot
      match got with
      | some m =>
        if m.data.size != 0 && Wire.u8 m.data 0 == 2 then
          y := y.unregister (if hr : v < registeredWith.size then registeredWith[v] else Array.emptyWithCapacity 0)
      | none => pure ()
    drained := drained.push { y with queue := Array.emptyWithCapacity 4 }
  return drained

/-- The slots a block's tables of the accounts it changes start with (`step`'s `touchedSlots`, and its layer,
`World.top`): 1,024, and four for each address its transactions name, at most `most`. Both grow as they fill
(`Sbpf.accountLinkGrowing`, `Held.keep`), so the start only spares growing them; where an account is found
does not depend on it. -/
def blockSlots (txs : Array Tx.Transaction) (most : Nat) : Nat := Id.run do
  let mut n := 1024
  for tx in txs do
    n := n + 4 * tx.message.keys.size
    if n >= most then
      return most
  return n

set_option maxHeartbeats 400000 in
/-- Executes block `w` on its parent's chain `c`, over the final world, which it only reads. The chain it
leaves has one layer more: what the block changed. The signature checkers, if any, asked of the block by
the caller (`askChecks`), check the block's signatures meanwhile, after what its signature-checking
programs' instructions find, which is read before its transactions run. As a leader (`Options.choose`, and
`stream0`), the block's transactions are those of `stream0.offered` that may go in, and more as they come
until the stream's deadline; they go out in batches as they are chosen, and the block's blockhash and time
are the stream's. With workers (`pool0`), the transactions run on them (`Parallel`); what was worked out ahead for this block is `ahead0` (`Ahead`), and
while they run, what can be for the block expected next, `following` (returned in `Executed.ahead`).
`keepLayer` builds the lookup filter when descendants may use this layer. -/
def step (base : World) (c : Chain) (w : Waiting) (o : Options) (firstBlock : Bool) (askChecker hearChecker : Array UInt64)
    (stream0 : Stream) (pool0 : Array Parallel.Worker) (ahead0 : Ahead) (following : Option Waiting) (keepLayer : Bool) : IO Executed := do
  let slot := w.slot
  let parent := c.slot
  let block := w.block
  let latest := c.latest
  let mut world : World := { base with below := c.layers, top := Held.empty (blockSlots block.transactions 16384) }
  -- (the reads of the store and of the account cache, counted from here: `AccountCache.Cache.line`)
  base.cache.restart o.timing
  let mut machine := c.machine
  let mut manifest := c.manifest
  let mut leaderVotes := c.leaderVotes
  let mut leaderCollectors := c.leaderCollectors
  let mut owing := c.owing
  let mut owingFrom := c.owingFrom
  let mut supply := c.supply
  let mut height := c.height
  let mut rankedOrder := c.ranked
  let mut rankedEpoch := c.rankedEpoch
  let mut pool := pool0
  -- (where the time goes: `Phase`)
  let mut us ← Phase.start
  -- what this bank registers with its blockhash, from its parent's and the signatures the parent processed;
  -- what a durable nonce records as it advances is the parent's, registered with the latest blockhash
  let lamportsPerSignature := FeeRate.derive (FeeRate.ofBytes manifest.governor) c.lamportsPerSignature c.signatures
  -- A block received: no transaction in it may have been processed before, in it or in one of the last 151
  -- blocks on its chain (Agave's status cache), or the block is dead to Agave, and is not voted on.
  -- (what was worked out ahead is this block's on this parent, or nothing is taken from it)
  let fits := !o.choose && ahead0.slot != 0 && ahead0.slot == slot && ahead0.id == w.id && ahead0.parent == c.slot
    && ahead0.parentId == c.id && ahead0.txs.size == block.transactions.size
  let pairs : Array (UInt64 × UInt64) := if o.choose then Array.emptyWithCapacity 0 else pairsOf block.transactions (if fits then ahead0.pairs else Array.emptyWithCapacity block.transactions.size)
  if !o.choose then
    let again := repeatedAhead c.processed pairs (if fits then ahead0 else Ahead.none)
    if again != "" then
      return ⟨c, again, 0, 0, Array.emptyWithCapacity 0, noStream, pool, us, Ahead.none⟩
    -- (and, in the first 151 blocks after the snapshot, the slots before it: the snapshot's status cache, as
    -- Agave looks it up, by its own hash of the message under the transaction's blockhash)
    -- (those worked out ahead not asked again: up to the first found there, if one was)
    if c.processed.size < 151 && o.snapshot.buckets.size != 0 then
      for h : t in [(if fits then ahead0.before else 0):block.transactions.size] do
        let tx := block.transactions[t]
        if StatusCache.has o.snapshot tx.message.blockhash (StatusCache.messageHash tx.signed) then
          return ⟨c, s!"transaction {t} was processed already, before the snapshot (AlreadyProcessed)", 0, 0,
            Array.emptyWithCapacity 0, noStream, pool, us, Ahead.none⟩
  us ← Phase.lap us Phase.cache
  -- what the signature-checking programs' instructions find, as the signature checkers worked it out (asked
  -- by the caller, `askChecks`, usually while the block before ran): what they did not send, or sent for
  -- transactions other than this block's, is worked out as each runs (`Bank.takeCodes`)
  -- (a block without such instructions does not wait for them, nor one run on workers, which work them out:
  -- what the checkers send is passed over later)
  let mut precompiled : Array (Array UInt64) := Array.emptyWithCapacity 0
  if !o.choose && askChecker.size != 0 && pool0.size == 0 && Bank.anyPrecompile block.transactions then
    precompiled := Array.replicate block.transactions.size (Array.emptyWithCapacity 0)
    for fd in hearChecker do
      match ← hearPart fd slot codesPart with
      | some answer => precompiled := Bank.takeCodes precompiled block.transactions answer
      | none => pure ()
    if o.checkCodes then
      for h : t in [0:block.transactions.size] do
        let mine := Bank.precompileCodes block.transactions[t]
        let theirs := if hc : t < precompiled.size then precompiled[t] else Array.emptyWithCapacity 0
        let mut same := theirs.size == mine.size
        for k in [0:min theirs.size mine.size] do
          if hk : k < theirs.size ∧ k < mine.size then
            if theirs[k]'hk.1 != mine[k]'hk.2 then
              same := false
        if theirs.size != 0 && !same then
          stopAt o.stopFile slot s!"slot {slot}: the signature checkers' codes for transaction {t} differ from those worked out here"
          return ⟨c, s!"the signature checkers' codes for transaction {t} differ", 0, 0, Array.emptyWithCapacity 0, noStream, pool, us, Ahead.none⟩
  us ← Phase.lap us Phase.checks
  let started ← Sys.monoMs
  -- every account this block changes, as it was before the block (its table grows as it fills: a block
  -- may change more accounts than it first has room for)
  let mut touched : Array Sbpf.Account := Array.emptyWithCapacity 4096
  let mut touchedSlots : Array UInt64 := Array.replicate (blockSlots block.transactions 65536) 0
  -- what each of them added to the lattice hash, where the last block to change it left that on record
  let mut touchedHashes : Array ByteArray := Array.emptyWithCapacity 4096
  -- ---- a new bank: the parent's hash joins the recent slot hashes, and the clock moves to this slot
  let oldHashes ← world.get Sbpf.slotHashesSysvar
  let newHashes := { oldHashes with data := slotHashesWith oldHashes.data parent c.bankHash }
  let oldClock ← world.get Sbpf.clockSysvar
  let epoch := epochOf manifest slot
  -- the first block of an epoch settles the one that ended, and starts its own clock
  let turning := Wire.u64 oldClock.data 16 != epoch
  let newClock := { oldClock with data := clockData slot (Wire.u64 oldClock.data (if turning then 32 else 8)) epoch (leaderEpochOf manifest slot) (Wire.u64 oldClock.data 32) }
  height := height + 1
  -- The first block of an epoch turns on the features waiting, before anything else (`Features.activate`):
  -- their accounts say so, and rent and inflation change with some of them. One this client does not have
  -- the rules of stops it here.
  if turning then
    let unknown := Features.laterOn (← laterAccounts world) true
    if unknown != "" then
      stopAt o.stopFile slot s!"slot {slot} turns on features this client does not know the rules of: {unknown}"
    let accounts ← featureAccounts world
    let before := Features.slots accounts slot
    let (after, writes) := Features.activate before accounts slot
    let newly := Features.setOf after &&& ~~~(Features.setOf before)
    if newly != 0 then
      if newly &&& Features.missing != 0 then
        stopAt o.stopFile slot s!"slot {slot} turns on features this client does not have the rules of yet: {Features.names (newly &&& Features.missing)}"
      let mut changes := writes
      if Features.perByte newly != 0 then
        changes := changes.push (Features.rentAt (← world.get Sbpf.rentSysvar) (Features.perByte newly))
      if Features.has newly Features.zkToken then
        let old ← world.get Features.zkTokenProgram
        if old.owner != Features.nativeLoader then
          supply := supply - old.lamports + 1
          changes := changes.push ⟨Features.zkTokenProgram, Features.nativeLoader, 1, "zk_token_proof_program".toUTF8, true⟩
      for a in changes do
        let was ← world.get a.key
        touchedSlots := Sbpf.accountLinkGrowing touchedSlots touched was.key
        touched := touched.push was
        touchedHashes := touchedHashes.push (world.hashOf was.key)
        world := world.keep a true
      machine := { machine with features := Features.setOf after }
      -- (full inflation turned on now starts inflation's years, as Agave counts them, from the epoch before)
      manifest := { manifest with inflationFrom := ← inflationFromIn world manifest }
      manifest := { manifest with inflation := inflationAfter manifest after (slot - 1) }
      IO.println s!"slot {slot}: turned on {Features.names newly}"
    -- the slot-time features are turned on as the others are; slots shorten from the next epoch's first
    -- slot, and the regimes are worked out anew from the same baseline (Agave's `refresh_slot_params`)
    let mut timeAccounts : Array Sbpf.Account := Array.emptyWithCapacity 4
    for key in SlotTime.keys do
      timeAccounts := timeAccounts.push (← world.get key)
    let (_, timeWrites) := Features.activate (Features.slots timeAccounts slot) timeAccounts slot
    if timeWrites.size != 0 then
      for a in timeWrites do
        let was ← world.get a.key
        touchedSlots := Sbpf.accountLinkGrowing touchedSlots touched was.key
        touched := touched.push was
        touchedHashes := touchedHashes.push (world.hashOf was.key)
        world := world.keep a true
      manifest := { manifest with regimes := ← slotRegimes o.genesis world manifest }
      let next := SlotTime.at_ manifest.regimes (slot + manifest.slotsPerEpoch)
      IO.println s!"slot {slot}: turned on {timeWrites.size} slot-time feature(s): from slot {next.from_}, slots last {next.ns / 1000000} ms"
  -- Fast leader handover (`Solana.Block`): a block with an `UpdateParent` marker is what follows the marker,
  -- built on the parent it names (here `c`: `savedBlock`), and is valid only with the feature on, as of this
  -- block (one turned on in its epoch's first block counts there); without it Agave finds it dead
  -- (`SpuriousUpdateParent`)
  if block.update != 0 && !Features.handover machine.features then
    return ⟨c, "it has an UpdateParent marker, and fast leader handover is not on (SpuriousUpdateParent)", 0, 0,
      Array.emptyWithCapacity 0, noStream, pool, us, Ahead.none⟩
  -- (what an account must hold is asked of the machine below: it needs the chain's rent from the start)
  let rent ← world.get Sbpf.rentSysvar
  machine := { machine with sysvars := { machine.sysvars with rent := rent.data } }
  let mut opening : Array Sbpf.Account := Array.emptyWithCapacity 2
  -- (the accounts of `opening` as a payout found them, where it did)
  let mut openingFound : Array Sbpf.Account := Array.emptyWithCapacity 0
  if turning then
    -- (the stake rewards a block pays: by the slot params of this, the epoch's first block, the slot-time
    -- features just turned on included, as Agave sets them before it counts the blocks)
    let perBlock := Epoch.rewardsPerBlock (SlotTime.at_ manifest.regimes slot)
    -- (and what each validator admitted pays: Agave's `vat_to_burn_per_epoch`, of the same slot params)
    let fee := Epoch.admissionFee (SlotTime.at_ manifest.regimes slot)
    let turnFrom ← Sys.monoMs
    let stakeKeys := Epoch.distinct (world.allStakeKeys manifest)
    let keysAt ← Sys.monoMs
    let sc ← if ← StakesCache.on o.stakesCache then pure o.stakesCache else pure 0
    let (writes, supplyNow, rows, starts, nextStakes) ← turnCached sc o.rewardWorkers o.timing slot world machine manifest stakeKeys epoch supply height latest perBlock fee
    if o.timing then
      IO.println s!"slot {slot}: epoch {epoch} begins at block height {height}: its stake rewards worked out in {(← Sys.monoMs) - turnFrom} ms ({stakeKeys.size / 32} stake accounts listed in {keysAt - turnFrom} ms)"
    opening := writes
    supply := supplyNow
    owing := rows
    owingFrom := starts
    manifest := { manifest with epochStakes := manifest.epochStakes.push nextStakes }
    leaderVotes := LeaderSchedule.table manifest 1
    leaderCollectors := LeaderSchedule.table manifest 2
  else
    -- the blocks after it each pay a share of the stake rewards
    let payFrom ← Sys.monoMs
    let (writes, found, created, owingNow, owingFromNow) ← payShare world machine owing owingFrom height epoch
    if o.timing && owingFrom.size >= 2 then
      let took := (← Sys.monoMs) - payFrom
      let share := (height - Wire.u64 (← world.get Sbpf.epochRewardsSysvar).data 0).toNat
      if h : share < owingFrom.size ∧ share + 1 < owingFrom.size then
        IO.println s!"slot {slot}: stake rewards of epoch {epoch - 1}, block {share + 1} of {owingFrom.size - 1}: {owingFrom[share + 1]'h.2 - owingFrom[share]'h.1} accounts paid in {took} ms"
    opening := writes
    openingFound := found
    supply := supply + created
    owing := owingNow
    owingFrom := owingFromNow
  -- the last restart slot: the last hard fork at or below this slot, written when that changes, after the clock
  -- (`Bank::update_last_restart_slot`; an account that is missing or does not parse is written too, with at least
  -- the lamports its rent asks for, and the supply grows by what it gained). Never, on mainnet's blocks since its
  -- last restart.
  let oldRestart ← world.get Sbpf.lastRestartSlotSysvar
  let restartSlot := Snapshot.lastRestart manifest.hardForks slot
  let restartRead := oldRestart.lamports != 0 && oldRestart.data.size >= 8
  let mut openingAll := (opening.push newHashes).push newClock
  if !restartRead || Wire.u64 oldRestart.data 0 != restartSlot then
    let lamports := max (if oldRestart.lamports != 0 then oldRestart.lamports else 1) (machine.rentMinimum 8)
    supply := supply - oldRestart.lamports + lamports
    openingAll := openingAll.push ⟨Sbpf.lastRestartSlotSysvar, Sbpf.sysvarOwner, lamports, u64 restartSlot, false⟩
  for h : i in [0:openingAll.size] do
    let a := openingAll[i]'h.upper
    -- (a stake account a payout found is as it found it still, unless one before it here changed it)
    let was ← if h2 : i < openingFound.size then
        if Sbpf.accountAt touchedSlots touched a.key == Sbpf.notFound then pure (openingFound[i]'h2) else world.get a.key
      else world.get a.key
    touchedSlots := Sbpf.accountLinkGrowing touchedSlots touched was.key
    touched := touched.push was
    touchedHashes := touchedHashes.push (world.hashOf was.key)
    world := world.keep a true
  let schedule ← world.get Sbpf.epochScheduleSysvar
  let rewards ← world.get Sbpf.epochRewardsSysvar
  let history ← world.get Sbpf.stakeHistorySysvar
  let restart ← world.get Sbpf.lastRestartSlotSysvar
  let clock : Sbpf.Clock := ⟨slot, Wire.u64 newClock.data 8, epoch, Wire.u64 newClock.data 24, Wire.u64 newClock.data 32⟩
  let sysvars : Sbpf.Sysvars := ⟨rent.data, schedule.data, rewards.data, newHashes.data, history.data, Wire.u64 restart.data 0, 0⟩
  -- (programs may ask for the stake active in this epoch: it was settled when the epoch began, as the next one's stakes)
  if machine.stakes.size == 0 || turning then
    let current := stakesOf manifest (epoch + 1)
    let mut packed := u64 current.total
    for v in current.voters do
      packed := Wire.putU64 (packed ++ v.vote) v.stake
    machine := { machine with stakes := packed }
  machine := { machine with clock := clock, blockhash := latest, lamportsPerSignature := c.lamportsPerSignature, sysvars := sysvars }
  us ← Phase.lap us Phase.bank
  -- (with --conflicts: what the block before stood in the way of, `Conflicts`; counted in the plan's phase)
  let conflicting ← if o.conflicts && !o.choose && c.changed.size != 0 then
      pure (some (Conflicts.of c.changedSlots c.changed block.transactions (← usesAll world block.transactions).2))
    else pure none
  -- (with workers: each is told of the block, and which transaction waits for which is planned now)
  let parallel := pool.size != 0 && !o.choose && !o.lines && o.trace == Sbpf.notFound
  -- (with --main-program-stubs: the programs sent to workers registered here only as versions, `Bank.withProgramStubs`;
  -- one is read when a transaction run here calls it, its code gathered with the transaction's: `Bank.readStubs`)
  let stubbing := parallel && o.mainStubs
  if parallel then
    let message := Parallel.blockMessage machine
    for x in pool do
      let _ ← x.ask.push 0 message
  -- (with workers: the accounts each transaction uses, which earlier ones it waits for, the place of each of
  -- its accounts and the address first entered at each place (`Parallel.plan`), which may change an address
  -- table, and whom each frees once kept)
  -- (as worked out ahead, where it was: the uses of the first transactions, or all of it)
  let thePlan ← if parallel then planAhead world block.transactions (if fits then ahead0 else Ahead.none)
    else pure (Plan.of (Array.emptyWithCapacity 0) (Array.emptyWithCapacity 0) block.transactions)
  let ⟨planned, planUses, deps, places, firsts, writers, writesTable, waits, unlocks, free⟩ := thePlan
  -- (with workers, the last of them runs no transactions: it hashes, as the block goes, each account that
  -- no later transaction may change (`lastWriter`, one more than the last that may write at each place);
  -- what it sent back is used at the end if the account is then still as it was hashed)
  let txWorkers := if parallel && pool.size >= 2 then pool.size - 1 else pool.size
  let hashing := parallel && pool.size >= 2
  let lastWriter := if hashing then writers else Array.emptyWithCapacity 0
  -- (with --store-hints: the store asked to start reading what the block names and is not held, all at once)
  -- (after quiet blocks, only now and then: `hintFew`)
  if o.storeHints then
    let quiet ← world.cache.counter AccountCache.cHintQuiet
    if quiet < hintQuiet || quiet % hintEvery == 0 then
      let hintFrom ← Sys.nowUs
      let keys := hintKeys block.transactions planned
      let (asked, indexed, _) ← world.hint keys (setFor keys.size)
      world.cache.setCounter AccountCache.cHintQuiet (if asked < hintFew then quiet + 1 else 0)
      if o.timing then
        IO.println s!"timing: slot {slot}: store hints: {asked} accounts not held asked for ahead, {indexed} of them by the snapshot's index, in {(← Sys.nowUs) - hintFrom} us"
    else
      world.cache.setCounter AccountCache.cHintQuiet (quiet + 1)
  let mut aside := Aside.empty
  -- (where the time reading accounts went beyond the phases, for the `timing` line that splits it: `Reads`)
  let mut reads := Reads.none
  us ← Phase.lap us Phase.plan
  -- (with --critical-path: where the time went along the block's critical path, `CritPath`)
  let mut cp := if parallel && o.criticalPath then CritPath.create block.transactions.size (Phase.at_ us Phase.mark) else CritPath.none
  -- (how many each waits for still, those free to go (in order), those whose answer came, and those too large
  -- to send; which workers hold each account as the last sent that may change it leaves it (a bit each), where
  -- each went (`Parallel.idle`, ...), and for each worker those that may follow what it has in hand)
  let mut waitsFor := waits
  -- (with `--dispatch 2`, those free to go go longest chain first: `Parallel.chainLengths`)
  let rank := if parallel && o.dispatch &&& Parallel.byChain != 0 then Parallel.chainLengths unlocks else Array.emptyWithCapacity 0
  let mut ready := Parallel.ranked free rank
  let mut arrived : Array Nat := Array.emptyWithCapacity 16
  let mut tooLarge : Array Nat := Array.emptyWithCapacity 0
  let n := if parallel then block.transactions.size else 0
  let mut answers : Array ByteArray := Array.replicate n ByteArray.empty
  let mut holders : Array UInt64 := Array.replicate firsts.size 0
  let mut onWorker : Array Nat := Array.replicate n Parallel.idle
  -- (the programs sent with each to its worker, registered there unless it answers that it did not hold an
  -- account it was to hold: `Worker.unregister`)
  let mut registeredWith : Array (Array ByteArray) := Array.replicate n (Array.emptyWithCapacity 0)
  let mut chained : Array (Array Nat) := Array.replicate pool.size (Array.emptyWithCapacity 0)
  -- (for the `workers` line, `Phase`: when each was sent (`Sys.nowUs`, with `Phase.behind` if its worker had
  -- others in hand), how many are not sent yet, and how many of those wait for others)
  let mut sentAt : Array UInt64 := Array.replicate n 0
  let mut unsent : UInt64 := n.toUInt64
  let mut blocked : UInt64 := 0
  for hk : k in [0:min n waits.size] do
    have : k < min n waits.size := hk.upper
    if waits[k]'(by omega) != 0 then
      blocked := blocked + 1
  -- (with workers: what is worked out meanwhile for the block expected next)
  let mut ahead : Ahead := match following with
    | some x => if parallel then Ahead.start x w c else Ahead.none
    | none => Ahead.none
  -- (and for this block's footer: its vote accounts (`Footer`), then their hashes, by the worker that hashes)
  let earlyCerts := Alpenglow.parse (if parallel && !o.choose then block.certificates else ByteArray.empty)
  let footing := parallel && !o.choose && earlyCerts.error == "" && (earlyCerts.rewardSlot == 0 || earlyCerts.rewardSlot + 8 == slot)
  -- (why not, for the timing line: `Footer.whyNot`)
  let notTried := if footing then "" else if !parallel then "no workers" else if o.choose then "as a leader"
    else if earlyCerts.error != "" then s!"the certificates the block came with do not parse ({earlyCerts.error})"
    else s!"the certificates the block came with reward slot {earlyCerts.rewardSlot}, not eight back"
  let mut footerSpec := Footer.start rankedOrder rankedEpoch
  -- (the times the loop below waited for an answer, each counted once, and of them those that found one at its
  -- first look: the footer is worked out in the others, while no answer is there)
  let mut waits : UInt64 := 0
  let mut atOnce : UInt64 := 0
  -- ---- the transactions, in order
  let mut signatures : UInt64 := 0
  let mut fees : UInt64 := 0
  -- of the fees: what was paid per signature (half of it is burned), the rest being priority fees
  let mut signatureFees : UInt64 := 0
  let mut failedCount : UInt64 := 0
  -- (`--token-native`: p-token's instructions, by how they ran: `Sbpf.tokenCount`)
  let mut tokenCount : Array UInt64 := Array.emptyWithCapacity 0
  let mut units : UInt64 := 0
  -- the transactions charged (as a leader: chosen), and those of them the status cache keeps; as a leader,
  -- what the chain has processed already, the block's costs, and its entries' bytes
  let mut kept : Array Nat := Array.emptyWithCapacity block.transactions.size
  let mut cached : Array UInt64 := Array.emptyWithCapacity (2 * block.transactions.size)
  -- (as a leader, with --timing: where the block's time went beyond executing its transactions, in µs: the
  -- status cache, waiting for transactions to come and how many came, ordering them, the cost checks, cutting
  -- entries into shreds and sending them; and how many were passed over before running and after)
  let tl := o.timing && o.choose
  let doneFrom ← if tl then Sys.nowUs else pure 0
  let mut done := Set64.create (if o.choose then 524288 else 1)
  if o.choose then
    for keys in c.processed do
      for hi : i in [0:keys.size / 2] do
        if done.count < 262144 then
          done := done.insert (if hk : 2 * i < keys.size then keys[2 * i] else 1)
  let doneTo ← if tl then Sys.nowUs else pure 0
  let doneUs := doneTo - doneFrom
  let mut leadTakeUs : UInt64 := 0
  let mut leadTakes : UInt64 := 0
  let mut leadCame : UInt64 := 0
  let mut leadOrderUs : UInt64 := 0
  let mut leadCostUs : UInt64 := 0
  let mut leadFlushUs : UInt64 := 0
  let mut leadPassed : UInt64 := 0
  let mut leadRefused : UInt64 := 0
  let mut costs := Leader.Costs.empty
  let mut costSlots : Array UInt64 := Array.emptyWithCapacity 0
  -- (a block received: what it costs as Agave counts it, within the limits of its slot; and the first limit
  -- it went over)
  let limits := Leader.limitsAt (SlotTime.at_ manifest.regimes slot)
  let mut tracker := Leader.Tracker.empty
  let mut over := ""
  let mut entryBytes : UInt64 := 0
  let streaming := o.choose && stream0.seed.size != 0
  let mut stream := stream0
  -- (with --timing: the longest transaction, and with workers the longest chain of those that wait one on
  -- another, by their times: `Slowest`)
  let chains := o.timing && parallel
  let mut slowest := Slowest.none
  let mut chainUs : Array UInt64 := Array.replicate (if chains then n else 0) 0
  let mut chainTxs : Array UInt64 := Array.replicate (if chains then n else 0) 0
  let mut candidates := block.transactions
  let mut upto := 0
  while upto < candidates.size || streaming do
    if upto >= candidates.size then
      -- (a leader: what was chosen goes out, and more is waited for, until the slot's time is up; those that
      -- come are tried most fee for the block first)
      let f0 ← if tl then Sys.nowUs else pure 0
      stream ← stream.flush
      let now ← Sys.monoMs
      let f1 ← if tl then Sys.nowUs else pure 0
      leadFlushUs := leadFlushUs + (f1 - f0)
      if now >= stream.deadline || stream.intake.base == 0 then
        break
      let got ← stream.take (min (now + 50) stream.deadline)
      let f2 ← if tl then Sys.nowUs else pure 0
      leadTakeUs := leadTakeUs + (f2 - f1)
      leadTakes := leadTakes + 1
      leadCame := leadCame + got.size.toUInt64
      let mut parsed : Array Tx.Transaction := Array.emptyWithCapacity got.size
      let mut keys : Array UInt64 := Array.emptyWithCapacity got.size
      for b in got do
        let p := (Tx.parseAt b 0).1
        parsed := parsed.push p
        keys := keys.push (Leader.priority p)
      let came ← Sys.monoMs
      for k in Leader.order keys do
        if h : k < parsed.size ∧ k < got.size then
          candidates := candidates.push (parsed[k]'h.1)
          stream := { stream with offered := stream.offered.push (got[k]'h.2), times := stream.times.push came }
      if tl then
        leadOrderUs := leadOrderUs + ((← Sys.nowUs) - f2)
      continue
    -- (with --leader-deadline: once the slot's time is up, what is held and has not run is left out: the
    -- branch above sends what was chosen and closes the block)
    if streaming && o.leaderDeadline && (← Sys.monoMs) >= stream.deadline then
      upto := candidates.size
      continue
    -- (which one now: the next in order; with workers, whichever answer comes first, each going out as soon
    -- as all it waits for are kept, to a free worker, or before, to the worker all it still waits for went to;
    -- one too large to send runs here)
    let mut t := upto
    upto := upto + 1
    let mut answered := ByteArray.empty
    let mut here := false
    if parallel then
      -- (the sleeps with no answer, and when the wait was first looked at: `Parallel.timedOut`)
      let mut naps : UInt64 := 0
      let mut since : UInt64 := 0
      repeat
        if hl : 0 < tooLarge.size then
          t := tooLarge[0]
          tooLarge := Parallel.removeAt tooLarge 0
          here := true
          if cp.on then
            cp := cp.taken t (← Sys.nowUs)
          break
        if ha : 0 < arrived.size then
          -- (the earliest that came)
          let mut best := 0
          for hk : k in [0:arrived.size] do
            if arrived[k] < (if hb : best < arrived.size then arrived[best] else 0) then
              best := k
          t := if hb : best < arrived.size then arrived[best] else arrived[0]
          answered := if hs : t < answers.size then answers[t] else ByteArray.empty
          arrived := Parallel.removeAt arrived best
          answers := if hs : t < answers.size then answers.set t ByteArray.empty hs else answers
          if cp.on then
            cp := cp.taken t (← Sys.nowUs)
          break
        -- to each worker: one that may follow what it has in hand (`Parallel.follows`), while it has fewer than
        -- `Parallel.depth`; or, when it has none, the earliest free to go (`Parallel.choose`, by `--dispatch`)
        let mut cursor := 0
        repeat
          let mut hands : Array Nat := Array.emptyWithCapacity pool.size
          -- (and with `--dispatch 8`, what each has in hand: `Parallel.behindOwn`)
          let mut queues : Array (Array Nat) := Array.emptyWithCapacity pool.size
          for x in pool do
            hands := hands.push x.queue.size
            if o.dispatch &&& Parallel.behindOwn != 0 then
              queues := queues.push x.queue
          let (wi, u, chained2, ready2) := Parallel.chooseBy o.dispatch cursor txWorkers hands chained ready onWorker queues deps
          chained := chained2
          ready := ready2
          if u == Parallel.idle then
            break
          cursor := wi
          let inHand := if hh : wi < hands.size then hands[wi] else Parallel.depth
          if hw : wi < pool.size then
            -- (sent ahead of what it waits for being kept)
            let early := (if hv : u < waitsFor.size then waitsFor[u] else 0) != 0
            let other := if hu : u < candidates.size then candidates[u] else Tx.failed ""
            let gathering ← Sys.nowUs
            let (fresh2, keys2, accounts2, named2, known2) ← gather world machine latest c.recent other false
            for a in fresh2 do
              world := world.keep a false
            let gathered ← Sys.nowUs
            -- (the programs whose code was read are registered here too, which versions the code workers hold)
            let programsBefore := machine.ids.size
            -- (with --main-program-stubs, only as far as which version each is: `Bank.withProgramStubs`)
            machine := if stubbing then ((⟨machine, accounts2, latest, c.lamportsPerSignature⟩ : Bank.Bank).withProgramStubs keys2).machine
              else ((⟨machine, accounts2, latest, c.lamportsPerSignature⟩ : Bank.Bank).withPrograms keys2 false).machine
            let registered ← Parallel.clockAfter machine.ids.size
            reads := reads.loaded programsBefore machine (registered - gathered)
            reads := { reads with lookups := reads.lookups + (gathered - gathering) }
            -- the code of the programs this worker lacks goes with it (kept in memory once read: the other
            -- workers will want it too)
            let (lacking, codes) := pool[wi].lacks machine accounts2
            let mut sending := accounts2
            -- (timed only when there is code to fetch)
            if codes.size != 0 then
              let fetching ← Sys.nowUs
              for h in codes do
                if Bank.find sending h == Sbpf.notFound then
                  let (remembering, code) ← world.fetch h
                  world := remembering
                  sending := sending.push code
              reads := { reads with lookups := reads.lookups + ((← Sys.nowUs) - fetching) }
            -- which of its accounts the worker holds as the last sent that may change them leaves them (each
            -- account as planned, and alone at its place)
            let mine := if hp : u < places.size then places[u] else Array.emptyWithCapacity 0
            let uses := if hp : u < planUses.size then planUses[u] else Array.emptyWithCapacity 0
            let aligned := wi < 64 && sameKeys (if hp : u < planned.size then planned[u] else Array.emptyWithCapacity 0) keys2
              && mine.size.toUInt64 == named2.toUInt64 + keys2.size.toUInt64
            let (owns, holds) := Parallel.holdsOf mine firsts holders accounts2 aligned wi
            -- (one sent ahead only with every account placed, no code to go with it, and every account that
            -- those it waits for may write held by the worker: `Parallel.mayGo`)
            let pending := if early then Parallel.pendingWrites (if hd : u < deps.size then deps[u] else Array.emptyWithCapacity 0)
              onWorker places planUses else Array.emptyWithCapacity 0
            if Parallel.mayGo early mine owns holds pending lacking.size then
              let (worker, out, how, drop) := pool[wi].request machine sending (named2.toUInt64 + keys2.size.toUInt64).toNat lacking holds
                o.programCache slot
              let bytes ← Parallel.sendTxSized worker.ask pool[wi].forget other.serialize
                (if known2 then other.message.blockhash else latest) out how lacking drop
              let pushed := bytes != 0
              -- (the one it follows on its worker, for `CritPath`)
              let prevOnWorker := if hq : 0 < worker.queue.size then worker.queue[worker.queue.size - 1] else Parallel.idle
              if pushed then
                -- (of those it was told to forget, those changed came first: `Worker.dropFirst`)
                reads := { reads with evicted := reads.evicted + (drop.size - min drop.size pool[wi].dropFirst.size).toUInt64 }
                pool := pool.set wi { worker with queue := worker.queue.push u } hw
                -- (who holds what now, and those that wait for it may follow it there)
                let (onWorker2, holders2, chained3) := Parallel.tookIt onWorker holders chained u wi mine owns uses aligned
                  unlocks deps writesTable
                onWorker := onWorker2
                holders := holders2
                chained := chained3
                if hr : u < registeredWith.size then
                  registeredWith := registeredWith.set u lacking hr
                let sent ← Sys.nowUs
                cp := cp.sent u gathering sent bytes prevOnWorker
                if hs : u < sentAt.size then
                  sentAt := sentAt.set u (if inHand != 0 then sent ||| Phase.behind else sent) hs
                unsent := unsent - 1
                if early then
                  blocked := blocked - 1
              else if !early then
                tooLarge := tooLarge.push u
                let (onWorker2, holders2) := Parallel.runsHere onWorker holders u mine uses aligned
                onWorker := onWorker2
                holders := holders2
                unsent := unsent - 1
        us ← Phase.lap us Phase.send
        let waitFrom := Phase.at_ us Phase.mark
        -- (what this wait is for: `Phase.waitSeen`)
        let mut empty : UInt64 := 0
        for wi in [0:txWorkers] do
          if hw : wi < pool.size then
            if pool[wi].queue.size == 0 then
              empty := empty + 1
        let waitedBefore := Phase.at_ us Phase.wait
        waits := waits + 1
        let mut heard := false
        let polled ← if cp.on then Sys.nowUs else pure 0
        for wi in [0:pool.size] do
          if hw : wi < pool.size then
            let x := pool[wi]
            if hq : 0 < x.queue.size then
              match ← x.hear.pop with
              | none => pure ()
              | some m =>
                let v := x.queue[0]
                cp := cp.heard v polled
                answers := if ha : v < answers.size then answers.set v m.data ha else answers
                arrived := arrived.push v
                pool := if hp : wi < pool.size then pool.set wi { x with queue := Parallel.removeAt x.queue 0 } hp else pool
                heard := true
        if heard then
          atOnce := atOnce + 1
        -- (the hashes of a batch that came back)
        if hashing then
          aside ← aside.poll pool
        -- (an answer is looked for a while before sleeping, until one is seen: waking takes longer than a
        -- transaction often does; meanwhile, between looks, a little of what can be worked out ahead for the
        -- next block, `Ahead`)
        if !heard && tooLarge.size == 0 then
          for _ in [0:20000] do
            if heard then
              break
            for x in pool do
              if x.queue.size != 0 && !(← x.hear.isEmpty) then
                heard := true
            -- (the clock is read only around such work; a look that finds none pauses instead, `Mem.pause`:
            -- about 140 cycles on recent Intel cores, near what a reading of the clock took (`Sys.vdsoClock`)
            -- when every look made one, so the 20,000 looks last about as long)
            if !heard then
              if footing && footerSpec.pending then
                let working ← Sys.nowUs
                footerSpec ← footerSpec.work world earlyCerts manifest leaderVotes slot epoch block.producedAt 4
                let worked ← Sys.nowUs
                reads := { reads with footerUs := reads.footerUs + (worked - working) }
                cp := cp.worked working worked
              else if footing && hashing && footerSpec.sent < footerSpec.written.size && aside.sentIdx.size - aside.next < 2 then
                let working ← Sys.nowUs
                let (f, a) ← footerSpec.toAside aside pool
                footerSpec := f
                aside := a
                let worked ← Sys.nowUs
                reads := { reads with footerUs := reads.footerUs + (worked - working) }
                cp := cp.worked working worked
              else if ahead.pending o.snapshot then
                let working ← Sys.nowUs
                ahead ← ahead.work world o.snapshot
                let worked ← Sys.nowUs
                reads := { reads with aheadUs := reads.aheadUs + (worked - working) }
                cp := cp.worked working worked
              else
                Mem.pause
        if !heard && tooLarge.size == 0 then
          -- (every answer ring wakes the same waiter)
          if hp : 0 < pool.size then
            let waiter := pool[0].hear.waiter
            let seq ← waiter.prepare
            let mut quiet := true
            for x in pool do
              if x.queue.size != 0 && !(← x.hear.isEmpty) then
                quiet := false
            if quiet then
              waiter.commit seq 5
              -- (no answer for about a second: whether one can still come)
              naps := naps + 1
              if naps % 200 == 0 then
                since ← Parallel.timedOut pool since o.stopFile slot
            else
              waiter.cancel
        us ← Phase.lap us Phase.wait
        cp := cp.waited waitFrom (Phase.at_ us Phase.mark)
        us := Phase.waitSeen us empty (unsent - blocked) blocked (Phase.at_ us Phase.wait - waitedBefore)
    let tx := if h : t < candidates.size then candidates[t] else Tx.failed ""
    let raw := if h : t < stream.offered.size then stream.offered[t] else ByteArray.empty
    let msg := tx.message
    -- its accounts: those it names, those it takes from address tables, the tables, and the code of its programs
    -- (none for one a worker ran: what it changed is read against the accounts as they are now)
    let fromWorker := answered.size != 0
    let (fresh, keys, accounts, named, known) ← if fromWorker then
        pure ((Array.emptyWithCapacity 0 : Array Sbpf.Account), msg.keys, (Array.emptyWithCapacity 0 : Array Sbpf.Account), 0, knownIn c.recent msg.blockhash)
      else gather world machine latest c.recent tx stubbing
    for a in fresh do
      world := world.keep a false
    if o.lines then
      IO.println s!"begin {t}"
    us ← Phase.lap us Phase.load
    let traced := t == o.trace && (if o.traceSlot == 0 then firstBlock else slot == o.traceSlot)
    let capped := if traced then o.cap else 0
    let bank0 : Bank.Bank := ⟨{ machine with cap := capped }, accounts, (if known then msg.blockhash else latest), c.lamportsPerSignature⟩
    -- (with --main-program-stubs, a transaction run here has its programs that were registered only as versions read
    -- first: `Bank.readStubs`, their code gathered with it)
    let bank := if stubbing && !fromWorker then bank0.readStubs keys else bank0
    -- (as a leader: at most 64 accounts, not processed before, and room for its entry)
    let pair := if hp : t < pairs.size then pairs[t] else Leader.keys tx
    let key := pair.1
    let size := if o.choose then raw.size.toUInt64 + 56 else 0
    if o.choose && (keys.size > 64 || done.contains key || entryBytes + size > Leader.entryBytesMost) then
      leadPassed := leadPassed + 1
      continue
    if answered.size != 0 && Wire.u8 answered 0 == 2 then
      -- (what the workers still have in hand is waited for, so that the next block starts with nothing left;
      -- the programs sent with this one, and with any other answered so, are not registered where it went)
      if hashing then
        aside ← aside.drain pool o.stopFile slot
      let drained ← drainMissed pool t onWorker registeredWith arrived answers o.stopFile slot
      return ⟨c, s!"transaction {t}: a worker did not hold an account it was to hold", 0, 0, Array.emptyWithCapacity 0, noStream, drained, us, Ahead.none⟩
    -- (the machine as it is now: programs were registered while others were sent out)
    let receipt := if answered.size != 0 then Parallel.receiptOf answered { bank with machine := machine }
      else bank.processGiven tx false (if hc : t < precompiled.size then precompiled[t] else Array.emptyWithCapacity 0)
    -- (as a leader: only what is charged, and fits in what is left of the block's limits; its estimated cost
    -- counts until it has run, its actual cost after)
    if o.choose then
      let c0 ← if tl then Sys.nowUs else pure 0
      let cost := Leader.cost tx receipt.limit (Bank.budget msg keys).loadedLimit
      let allocated := Leader.allocated tx
      let writes := Leader.writable tx keys
      let fits := receipt.charged && (if o.leaderIndex then costs.fitsIn costSlots cost allocated writes else costs.fits cost allocated writes)
      if !fits then
        if tl then
          leadCostUs := leadCostUs + ((← Sys.nowUs) - c0)
        leadRefused := leadRefused + 1
        continue
      if o.leaderIndex then
        let (c2, s2) := costs.addIn costSlots (Leader.cost tx (min receipt.units receipt.limit) receipt.loaded) allocated writes
        costs := c2
        costSlots := s2
      else
        costs := costs.add (Leader.cost tx (min receipt.units receipt.limit) receipt.loaded) allocated writes
      done := done.insert key
      entryBytes := entryBytes + size
      stream := stream.add raw
      let c1 ← if tl then Sys.nowUs else pure 0
      leadCostUs := leadCostUs + (c1 - c0)
      if stream.bytes >= batchBytes then
        stream ← stream.flush
        if tl then
          leadFlushUs := leadFlushUs + ((← Sys.nowUs) - c1)
    -- (a block received: a transaction Agave cannot commit makes it dead (`Leader.received`); one it commits,
    -- a no-op too, counts its cost as it ran, as Agave's `check_block_cost_limits`; the accounts it writes are
    -- all of its own, those it took from tables too, as planned for one a worker ran)
    let mut noop := false
    if !o.choose && over == "" then
      let all := if fromWorker then (if hp : t < planned.size then planned[t] else keys) else keys
      let (dead, isNoop) := Leader.received machine.features known all.size receipt.charged receipt.error
      noop := isNoop
      if dead != "" then
        over := s!"transaction {t}: {dead}"
      else if receipt.charged || noop then
        let ran := if noop then receipt.limit else min receipt.units receipt.limit
        let (next, why) := tracker.add limits (Leader.executedCost tx ran receipt.loaded)
          (Leader.allocatedBy tx) (Leader.writableKeys tx all)
        tracker := next
        if why != "" then
          over := s!"transaction {t}: {why}"
    if receipt.charged then
      kept := kept.push t
    if receipt.charged || noop then
      cached := (cached.push pair.1).push pair.2
    let ranBefore := Phase.at_ us Phase.run
    us ← Phase.lap us (if fromWorker then Phase.take else Phase.run)
    if o.timing then
      let took := if fromWorker then Parallel.tookOf answered else Phase.at_ us Phase.run - ranBefore
      slowest := slowest.note tx t took
      if chains then
        let (cu, ct, mine, txs) := chainThrough chainUs chainTxs (if hd : t < deps.size then deps[t] else Array.emptyWithCapacity 0) t took
        chainUs := cu
        chainTxs := ct
        if mine > slowest.chainUs then
          slowest := { slowest with chainUs := mine, chainTxs := txs, chainLast := t }
    if fromWorker then
      cp := cp.answered t answered
      reads := reads.answer answered t
      us := Phase.add (Phase.add us Phase.onWorkers 1) Phase.workerUs (Parallel.tookOf answered)
      us := Phase.answerSeen us (if ho : t < onWorker.size then onWorker[t] else Parallel.idle)
        (if hs : t < sentAt.size then sentAt[t] else 0) answered
    else
      us := Phase.add us Phase.here 1
    machine := { receipt.bank.machine with clock := clock }
    signatures := signatures + tx.signatures.size.toUInt64
    units := units + receipt.units
    if receipt.error != "" then
      failedCount := failedCount + 1
      -- (`--token-native shadow`: the native run of p-token and the sBPF one differed)
      if RunBlock.findAt receipt.error.toUTF8 "TokenNativeShadowMismatch".toUTF8 0 == 0 then
        fail s!"slot {slot}: transaction {t}: p-token run natively and as sBPF differ: {receipt.error}"
    if machine.tokenNative != 0 then
      tokenCount := Sbpf.tokenCount tokenCount receipt.frames
    if receipt.charged then
      fees := fees + receipt.fee
      let mut paidFor := tx.signatures.size.toUInt64
      for ix in msg.instructions do
        if hp : ix.program < keys.size then
          let program := keys[ix.program]'hp
          if program == Bank.ed25519Program || program == Bank.secp256k1Program || program == Bank.secp256r1Program then
            paidFor := paidFor + Wire.u8 ix.data 0
      signatureFees := signatureFees + FeeRate.perSignature * paidFor
    -- what it changed is kept (each as it was, and as it is now)
    let mut balances := ""
    let mut changes : Array (Sbpf.Account × Sbpf.Account) := Array.emptyWithCapacity 8
    if fromWorker then
      for now in receipt.bank.accounts do
        if Bank.find receipt.bank.accounts now.key == changes.size then
          changes := changes.push ((← world.get now.key), now)
    else
      -- (the accounts it names follow the tables)
      for hk : k in [0:min keys.size (accounts.size - named)] do
        have : k < min keys.size (accounts.size - named) := hk.upper
        let key := keys[k]'(by omega)
        let found := Bank.find receipt.bank.accounts key
        let now := if hf : found < receipt.bank.accounts.size then receipt.bank.accounts[found]'hf else absent key
        if o.lines then
          balances := if k == 0 then toString now.lamports else s!"{balances},{now.lamports}"
        changes := changes.push (accounts[named + k]'(by omega), now)
    let mut again := false
    let mut forget := false
    let mut forgetBy := ByteArray.empty
    let mut batchIdx : Array Nat := Array.emptyWithCapacity 8
    let mut batchAcc : Array Sbpf.Account := Array.emptyWithCapacity 8
    for change in changes do
      let was := change.1
      let now := change.2
      if !(same was now) then
        if Sbpf.accountAt touchedSlots touched was.key == Sbpf.notFound then
          touchedSlots := Sbpf.accountLinkGrowing touchedSlots touched was.key
          touched := touched.push was
          touchedHashes := touchedHashes.push (world.hashOf was.key)
        world := world.keep now true
        if hashing && now.lamports != 0 && writesLast lastWriter planUses places t now.key then
          batchIdx := batchIdx.push (Sbpf.accountAt touchedSlots touched now.key)
          batchAcc := batchAcc.push now
        if now.owner == Bank.stakeProgram then
          world := world.staked now.key
        if parallel && (changesProgram was || changesProgram now) then
          if was.owner == Sbpf.loaderId || now.owner == Sbpf.loaderId then
            again := true
          else
            forget := true
            forgetBy := was.key
    if hashing && batchIdx.size != 0 then
      aside ← aside.send pool batchIdx batchAcc
    -- (a program of the upgradeable loader changed: it is registered again from what the transaction left, as
    -- `Bank.process` does, and every worker is sent it again before it next runs it. One of the older loaders'
    -- changed: every worker forgets every program before its next transaction, and is sent them again. What a
    -- worker is running does not use it, or it would have waited for this one.)
    -- (a worker that held such a program, or ran the transaction and so registered it again itself, is told
    -- with its next transaction to forget what it holds of it: `Worker.dropFirst`. It is sent the code again
    -- when it next runs it, as one it never held.)
    if again then
      let (_, keysNow, accountsNow, _, _) ← gather world machine latest c.recent tx false
      machine := ((⟨machine, accountsNow, latest, c.lamportsPerSignature⟩ : Bank.Bank).withPrograms keysNow true).machine
      let ranOn := if fromWorker then (if ho : t < onWorker.size then onWorker[t] else Parallel.idle) else Parallel.idle
      for wi in [0:pool.size] do
        if hw : wi < pool.size then
          let mut others : Array ByteArray := Array.emptyWithCapacity 64
          let mut drops := pool[wi].dropFirst
          for p in pool[wi].programs do
            let mut named := false
            for key in keysNow do
              if p.extract 0 32 == key then
                named := true
            if named then
              drops := drops.push (p.extract 0 32)
            else
              others := others.push p
          if wi == ranOn then
            for a in accountsNow do
              if a.owner == Sbpf.loaderId && Sbpf.loaderKind a == 2 then
                let mut named := false
                for key in keysNow do
                  if a.key == key then
                    named := true
                let mut listed := false
                for d in drops do
                  if d == a.key then
                    listed := true
                if named && !listed then
                  drops := drops.push a.key
          pool := pool.set wi { pool[wi].withPrograms others with dropFirst := drops } hw
    if forget then
      reads := { reads with forgets := reads.forgets + 1, forgetKey := forgetBy }
      machine := Parallel.forgetPrograms machine
      for wi in [0:pool.size] do
        if hw : wi < pool.size then
          let cleared : Array ByteArray := Array.emptyWithCapacity 0
          pool := pool.set wi { pool[wi].withPrograms (Array.emptyWithCapacity 64) with held := Array.emptyWithCapacity 64, forget := true, dropFirst := cleared } hw
    us ← Phase.lap us Phase.keep
    cp := cp.kept t (Phase.at_ us Phase.mark)
    if o.lines then
      IO.println s!"tx {t} {Base58.encode (if hs : tx.signatures.size ≠ 0 then tx.signatures[0]'(by omega) else ByteArray.empty)} err={if receipt.error == "" then "-" else receipt.error} charged={receipt.charged} fee={receipt.fee} cu={receipt.units} bal={balances}"
      for line in receipt.logs do
        IO.println s!"log {t} {line}"
      -- token accounts among its accounts, and what they hold afterwards (the amount is 8 bytes at offset 64)
      let mut tokens := ""
      for hk : k in [0:keys.size] do
        let found := Bank.find receipt.bank.accounts (keys[k]'hk.upper)
        if hf : found < receipt.bank.accounts.size then
          let a := receipt.bank.accounts[found]'hf
          if a.data.size >= 165 && (a.owner == tokenProgram || a.owner == token2022Program) && a.data.size != 82 && Wire.u8 a.data 108 != 0 then
            tokens := tokens ++ s!" {k}:{Wire.u64 a.data 64}"
      IO.println s!"tokens {t}{tokens}"
      let mut calls := ""
      for f in receipt.frames do
        calls := calls ++ s!" {f.depth}:{Base58.encode f.program}"
      IO.println s!"calls {t}{calls}"
      if receipt.why != "" then
        let mut missing := ""
        if RunBlock.findAt receipt.why.toUTF8 "status 6,".toUTF8 0 == 0 then
          for a in accounts do
            if a.data.size > 4 && Wire.u32 a.data 0 == 0x464c457f then
              missing := missingCalls a.data missing
            else if a.data.size > 49 && Wire.u32 a.data 45 == 0x464c457f then
              missing := missingCalls a.data missing
          for id in machine.ids do
            let code ← world.get id
            if code.owner == Sbpf.loaderId && code.data.size >= 36 then
              let holder ← world.get (code.data.extract 4 36)
              let mut used := false
              for key in keys do
                if key == id then
                  used := true
              if used then
                missing := missingCalls holder.data missing
        IO.println s!"why {t} {receipt.why}{if missing != "" then s!" · lacks:{missing}" else ""}"
    if traced then
      IO.println s!"    [{receipt.error}] [{receipt.why}] {receipt.units} units"
      for line in receipt.logs do
        IO.println s!"    {line}"
      for f in receipt.frames do
        let mut refs := ""
        for mt in f.metas do
          refs := refs ++ s!" {mt.index}{if mt.signer then "s" else ""}{if mt.writable then "w" else ""}"
        IO.println s!"    depth {f.depth} {Base58.encode f.program}:{refs} · {Hex.encode (f.data.extract 0 16)}"
      for hk : k in [0:min keys.size (accounts.size - named)] do
        have : k < min keys.size (accounts.size - named) := hk.upper
        let key := keys[k]'(by omega)
        let was := accounts[named + k]'(by omega)
        let found := Bank.find receipt.bank.accounts key
        let now := if hf : found < receipt.bank.accounts.size then receipt.bank.accounts[found]'hf else absent key
        IO.println s!"    account {k} {Base58.encode key} {was.lamports} -> {if found < receipt.bank.accounts.size then now.lamports else 0}"
        if found < receipt.bank.accounts.size && now.data != was.data && now.data.size <= 200 then
          IO.println s!"      data was {Hex.encode was.data}"
          IO.println s!"      data now {Hex.encode now.data}"
      Sys.exit 0
    -- (with workers: those that waited for this one may go once they wait for nothing more)
    -- (or may follow on the worker all those it still waits for went to)
    if parallel then
      if ho : t < onWorker.size then
        onWorker := onWorker.set t Parallel.kept ho
      let freed := if hu : t < unlocks.size then unlocks[t] else Array.emptyWithCapacity 0
      for v in freed do
        if hv : v < waitsFor.size then
          let left := waitsFor[v] - 1
          waitsFor := waitsFor.set v left hv
          if left == 0 && (if ho : v < onWorker.size then onWorker[v] else 0) == Parallel.idle then
            ready := Parallel.insertRanked ready v rank
            blocked := blocked - 1
      chained := Parallel.offer chained freed deps onWorker writesTable
  -- (the hashes still to come back)
  if hashing then
    aside ← aside.drain pool o.stopFile slot
  if cp.on then
    IO.println (cp.line slot deps txWorkers (Phase.at_ us Phase.wait))
  -- (with workers and --timing: how far the block's transactions could go at once, for the time waited)
  if o.timing && parallel then
    let longest := Parallel.longestChain (if rank.size != 0 then rank else Parallel.chainLengths unlocks)
    IO.println s!"timing: slot {slot}: dispatch {o.dispatch}: the longest run of transactions that wait one on another is {longest} of {n}"
  if o.timing then
    IO.println (slowest.line slot ((← Sys.monoMs) - started) chains)
  if tl then
    IO.println s!"timing: slot {slot}: as its leader: {kept.size} of {candidates.size} transactions in, {costs.total} units ({leadPassed} passed over before running: processed already, over 64 accounts or no room for their entry; {leadRefused} after: not charged, or over the cost limits); {leadCame} came during the slot, in {leadTakes} takes, {leadTakeUs / 1000} ms waiting for them; status cache {doneUs / 1000} ms, ordering {leadOrderUs / 1000} ms, cost checks {leadCostUs / 1000} ms, entries cut into shreds and sent {leadFlushUs / 1000} ms; deadline {stream.deadline}, now {← Sys.monoMs}"
  us ← Phase.lap us Phase.drain
  -- (a block received over the limits is dead to Agave, and is not voted on)
  if over != "" then
    return ⟨c, over, 0, 0, Array.emptyWithCapacity 0, noStream, pool, us, Ahead.none⟩
  -- ---- the block's end
  -- (a leader's block: its blockhash is that of the entries sent, and it is made now, within the bounds)
  -- (by the wall clock: a time of day, as the cluster's other validators keep it)
  let nowUs ← Sys.wallUs
  let time := if block.producedAt != 0 then block.producedAt else max stream.low (min (nowUs * 1000) stream.high)
  -- (and its footer rewards those who voted eight slots before, as the vote service found them by now)
  let found ← if streaming && stream.rewards != "" then rewardsFor stream.rewards slot stream.version stream.signers stream.deadline
    else pure ByteArray.empty
  let block := if streaming then { block with
      blockhash := Sha256.hash stream.hash, producedAt := time, certificates := if found.size != 0 then found else block.certificates }
    else block
  stream := { stream with time := time, certs := block.certificates }
  let mut closing : Array Sbpf.Account := Array.emptyWithCapacity 8
  -- the footer says when the block was produced: the clock takes the second, and an account keeps the nanoseconds
  let clockNow ← world.get Sbpf.clockSysvar
  closing := closing.push { clockNow with data := clockData slot (if turning then block.producedAt / 1000000000 else Wire.u64 clockNow.data 8) epoch (leaderEpochOf manifest slot) (block.producedAt / 1000000000) }
  closing := closing.push ⟨nanosecondClock, Sbpf.systemProgram, 946560, u64 block.producedAt, false⟩
  -- (its balance is fixed: what it is given or loses joins or leaves the supply, as Agave's
  -- `store_account_and_update_capitalization` does)
  let nanoBefore := (← world.get nanosecondClock).lamports
  supply := supply - nanoBefore + 946560
  -- the footer's certificates: who voted on the slot eight back (they are credited, and the leader with
  -- them), and who made the previous block final (their roots advance)
  let certs := Alpenglow.parse block.certificates
  if certs.error != "" then
    return ⟨c, certs.error, 0, 0, Array.emptyWithCapacity 0, noStream, pool, us, Ahead.none⟩
  if certs.rewardSlot != 0 && certs.rewardSlot + 8 != slot then
    return ⟨c, s!"its footer rewards slot {certs.rewardSlot}, which is not eight slots back", 0, 0, Array.emptyWithCapacity 0, noStream, pool, us, Ahead.none⟩
  -- (the vote accounts it credits, and for each the account as the footer leaves it: `Footer`; as far as it was
  -- worked out while the transactions ran, if every account it read is still the same)
  let mut footer := Footer.start rankedOrder rankedEpoch
  let mut footerAhead := false
  let mut readChanged := ByteArray.empty
  let mut howChanged := ""
  if footerSpec.stage != 0 then
    let (refreshed, changed) ← footerSpec.changed world
    readChanged := changed
    if readChanged.size == 0 then
      footer := refreshed
      footerAhead := true
    else if o.timing then
      howChanged ← footerSpec.howChanged world readChanged
  while footer.pending do
    footer ← footer.work world certs manifest leaderVotes slot epoch block.producedAt 1048576
  rankedOrder := footer.rankedOrder
  rankedEpoch := footer.rankedEpoch
  let votes := footer.votes
  let leaderReward := footer.leaderReward
  let leaderCredited := footer.leaderCredited
  let migrationEpoch := footer.migrationEpoch
  for a in footer.written do
    closing := closing.push a
  -- the block's hash joins the recent blockhashes
  let oldRecent ← world.get recentBlockhashesSysvar
  closing := closing.push { oldRecent with data := recentBlockhashesWith oldRecent.data block.blockhash lamportsPerSignature }
  -- the fees: half of what was paid per signature is burned, the rest goes to whoever collects for the leader
  let burned := signatureFees * 50 / 100
  let deposit := (fees - signatureFees) + (signatureFees - burned)
  let leader := LeaderSchedule.leaderAt leaderCollectors slot
  -- (what is burned, and what cannot be delivered, leaves the supply)
  supply := supply - burned - deposit
  if deposit != 0 && leader.size == 32 then
    -- (the footer may just have rewritten this very account: a leader's vote account can collect its fees)
    let mut collector ← world.get leader
    let mut rewritten := Sbpf.notFound
    for hk : k in [0:closing.size] do
      let c := closing[k]'hk.upper
      if c.key == leader then
        collector := c
        rewritten := k
    -- the collector is the leader's vote account (no questions asked), or a system account that this
    -- leaves exempt from rent; anything else, and the fees are burned
    let isVote := leader == LeaderSchedule.leaderAt leaderVotes slot
    let after := collector.lamports + deposit
    let rentOk := after >= machine.rentMinimum collector.data.size
      || (collector.lamports != 0 && collector.lamports < machine.rentMinimum collector.data.size)
    if isVote || (collector.owner == Sbpf.systemProgram && !(Bank.reserved leader) && (leader == incinerator || rentOk)) then
      if hr : rewritten < closing.size then
        closing := closing.set rewritten { collector with lamports := after } hr
      else
        closing := closing.push { collector with lamports := after }
      supply := supply + deposit
      if o.lines then
        IO.println s!"reward {Base58.encode leader} {deposit} {after}"
  -- this slot had a block
  let oldHistory ← world.get slotHistorySysvar
  closing := closing.push { oldHistory with data := slotHistoryWith oldHistory.data slot }
  -- what was sent to the incinerator in this slot is gone, the fees it may have just collected too
  -- (Agave's `run_incinerator`, after the fees are paid out: the account as the slot leaves it)
  let mut ashes ← world.get incinerator
  let mut ashesAt := closing.size
  for hk : k in [0:closing.size] do
    if (closing[k]'hk.upper).key == incinerator then
      ashes := closing[k]'hk.upper
      ashesAt := k
  let mut sent := ashesAt != closing.size
  for was in touched do
    if was.key == incinerator then
      sent := true
  if sent && ashes.lamports != 0 then
    if h : ashesAt < closing.size then
      closing := closing.set ashesAt (absent incinerator) h
    else
      closing := closing.push (absent incinerator)
    supply := supply - ashes.lamports
  for a in closing do
    let was ← world.get a.key
    if Sbpf.accountAt touchedSlots touched a.key == Sbpf.notFound then
      touchedSlots := Sbpf.accountLinkGrowing touchedSlots touched a.key
      touched := touched.push was
      touchedHashes := touchedHashes.push (world.hashOf a.key)
    world := world.keep a true
  let mut recent := c.recent ++ block.blockhash
  if recent.size > 32 * 151 then
    recent := recent.extract (recent.size - 32 * 151) recent.size
  let mut processed : Array (Array UInt64) := Array.emptyWithCapacity 152
  for hk : k in [(if c.processed.size >= 151 then c.processed.size - 150 else 0):c.processed.size] do
    processed := processed.push c.processed[k]
  processed := processed.push cached
  us ← Phase.lap us Phase.footer
  -- ---- the lattice hash moves by exactly what changed (`latticeMoved`)
  let (moved, sum, hashedAtEnd) ← latticeMoved world (if parallel then pool else Array.emptyWithCapacity 0) c.sum touched touchedHashes aside o.stopFile slot o.blake3
  world := moved
  if o.lines then
    for was in touched do
      let now ← world.get was.key
      IO.println s!"changed {Base58.encode was.key} {now.lamports} {Base58.encode now.owner} {now.data.size} {Hex.encode ((Sha256.hash now.data).extract 0 8)} was {was.lamports} {was.data.size} {Hex.encode ((Sha256.hash was.data).extract 0 8)}"
  us ← Phase.lap us Phase.lattice
  if o.timing && parallel then
    IO.println s!"timing: slot {slot}: footer worked out ahead {if footerAhead then "yes" else s!"no: {footerSpec.whyNot notTried waits atOnce readChanged howChanged}"} ({footer.sent} of its {footer.written.size} accounts sent to be hashed then), {hashedAtEnd} hashed at the end"
  if o.timing then
    IO.println s!"timing: slot {slot}: new bank {Phase.at_ us Phase.bank / 1000} ms, accounts read {(Phase.at_ us Phase.bank + Phase.at_ us Phase.plan + Phase.at_ us Phase.send + Phase.at_ us Phase.wait + Phase.at_ us Phase.load) / 1000} ms, transactions run {(Phase.at_ us Phase.run + Phase.at_ us Phase.take) / 1000} ms, changes kept {Phase.at_ us Phase.keep / 1000} ms, footer and closing {(Phase.at_ us Phase.drain + Phase.at_ us Phase.footer) / 1000} ms, lattice hash {Phase.at_ us Phase.lattice / 1000} ms"
  if o.timing && parallel then
    IO.println (reads.line slot us)
  let inner := Sha256.hash (c.bankHash ++ u64 signatures ++ block.blockhash)
  -- (and the hard forks between the parent and this slot, if any: none on mainnet's blocks since its last restart)
  let bankHash := Snapshot.withForks (Sha256.hash (inner ++ LtHash.bytes sum)) manifest.hardForks parent slot
  -- what the signature checkers found
  us ← Phase.lap us Phase.close
  let mut bad : UInt64 := 0
  for fd in hearChecker do
    let answer ← hearPart fd slot badPart
    bad := bad + (match answer with | some b => (if b.size == 8 then Wire.u64 b 0 else 0xFFFFFFFF) | none => 0xFFFFFFFF)
  us ← Phase.lap us Phase.checks
  if o.timing then
    IO.println s!"timing: slot {slot}: {← world.cache.line}"
  if o.timing && hearChecker.size != 0 then
    IO.println s!"timing: slot {slot}: waited {Phase.at_ us Phase.checks / 1000} ms for the signature checks"
  let took := (← Sys.monoMs) - started
  if tokenCount.size != 0 then
    IO.println (Sbpf.tokenLine slot tokenCount)
  -- (following the chain, with --timing: what each block held, beside where its time went)
  if o.live && o.timing && !(block.bankHash.size == 32 && bankHash != block.bankHash) then
    IO.println s!"timing: slot {slot}: {block.transactions.size} transactions ({failedCount} failed), {signatures} signatures, {Fmt.thousands units} compute units, {touched.size} accounts changed ({votes.size} vote accounts by the footer), fees {fees} · {took} ms"
  if !o.live || (block.bankHash.size == 32 && bankHash != block.bankHash) then
    IO.println s!"slot {slot}: {block.transactions.size} transactions ({failedCount} failed), {signatures} signatures, {Fmt.thousands units} compute units, {touched.size} accounts changed ({votes.size} vote accounts by the footer), fees {fees} · {took} ms"
    if o.lines then
      IO.println s!"footer: final slot {certs.finalSlot} ({certs.finalBits.size} bitmaps), reward slot {certs.rewardSlot} ({certs.rewardBits.size} bitmaps), leader reward {leaderReward} to {leaderCredited}, migration epoch {migrationEpoch}"
    IO.println s!"  bank hash  {Base58.encode bankHash}"
    IO.println s!"  the block's {Base58.encode block.bankHash}  {if bankHash == block.bankHash then "MATCH" else "(differs)"}{if hearChecker.size == 0 || o.live then "" else if bad == 0 then " · signatures valid" else s!" · {bad} SIGNATURES DO NOT VERIFY"}"
    -- (following the chain, a block shows up here only if its bank hash differs: then what went into it, as
    -- Agave logs a bank it freezes, and every account the block changed, as `--lines` shows them, to compare)
    if o.live then
      IO.println s!"  made of: parent bank hash {Base58.encode c.bankHash}, signatures {signatures}, last blockhash {Base58.encode block.blockhash}, accounts lattice hash checksum {Base58.encode (LtHash.checksum sum)}"
      IO.println s!"  epoch {epoch}, block height {height}, parent slot {c.slot}{if owing.size != 0 then s!", stake rewards still owed to {owing.size / 56} accounts" else ""}"
      if !o.lines then
        for was in touched do
          let now ← world.get was.key
          IO.println s!"changed {Base58.encode was.key} {now.lamports} {Base58.encode now.owner} {now.data.size} {Hex.encode ((Sha256.hash now.data).extract 0 8)} was {was.lamports} {was.data.size} {Hex.encode ((Sha256.hash was.data).extract 0 8)}"
  match conflicting with
  | some cf => IO.println (Conflicts.line slot parent block.transactions.size cf turning)
  | none => pure ()
  -- the programs' machine code, kept within its budget (`Sbpf.Machine.trim`)
  machine := machine.trim codeBudget slot
  let layer := if keepLayer then world.top.seal else world.top
  let next : Chain := ⟨slot, w.id, w.parent, block.parentId, bankHash, sum, block.blockhash, recent, supply, height, machine, manifest,
    leaderVotes, leaderCollectors, rankedOrder, rankedEpoch, owing, owingFrom, c.layers.push layer, processed,
    lamportsPerSignature, signatures, (if o.conflicts then touchedSlots else Array.emptyWithCapacity 0),
    (if o.conflicts then touched else Array.emptyWithCapacity 0)⟩
  -- (what was worked out for the next block, less what read an address table this block changed)
  return ⟨next, "", signatures, bad, kept, stream, pool, us, ahead.check touchedSlots touched⟩

/-- Position in `tree` of the chain of block `id` of `slot`, or `Sbpf.notFound`. -/
def chainAt (tree : Array Chain) (slot : UInt64) (id : ByteArray) : Nat := Id.run do
  for h : k in [0:tree.size] do
    if tree[k].slot == slot && tree[k].id == id then
      return k
  return Sbpf.notFound

/-- The chains of `tree` built on `c`, once `c` is final: each without the layer of `c`'s block, which the
final world now holds. The others are dropped. -/
def descendants (tree : Array Chain) (c : Chain) : Array Chain := Id.run do
  let mut kept : Array Chain := Array.emptyWithCapacity tree.size
  for d in tree do
    -- (a chain comes after the one it is built on)
    if (d.parent == c.slot && d.parentId == c.id) || chainAt kept d.parent d.parentId != Sbpf.notFound then
      let mut layers : Array Held := Array.emptyWithCapacity d.layers.size
      for h : i in [1:d.layers.size] do
        layers := layers.push (d.layers[i]'h.upper)
      kept := kept.push { d with layers := layers }
  return kept

/-- The chain of `c`'s block as it is now: the one `tree` holds for it, or `final` if its block is the final one;
`c` as it was if neither (its block is not on the chain made final). A chain kept aside (the leader's, noted
when its window was found ready or its slot before was made) is not in `tree`, and so keeps the layer of a
block made final since, which `descendants` took from those that are: a block built on it would keep that
layer below its own, and once a block of it is final, `World.settle` would take that layer again in place of
the block's own, which the final world would then never get. -/
def Chain.asNow (c : Chain) (tree : Array Chain) (final : Chain) : Chain :=
  let at_ := chainAt tree c.slot c.id
  if h : at_ < tree.size then tree[at_]
  else if c.slot == final.slot && c.id == final.id then final
  else c

/-- How many blocks a chain may run ahead of the final one. -/
def aheadMost : Nat := 32

/-! ## Leading

When the schedule names this node to lead the slots of a window, it makes their blocks: each built on the
one before, the first on the block that ended the window before, as soon as that block has been executed
here. A block holds the transactions received (`--transactions`) that may go in (`Leader`), the most fee
for the block they take first. It is made as it is executed (`step`, choosing, with a `Stream`): the header
goes out at once, the transactions in batches as they are chosen, more taken as they come until the slot's
time is up; then the footer with the bank hash and the tick that ends the slot. -/

/-- The name this client gives in its blocks' footers. -/
def producer : ByteArray := "lean-client".toUTF8

/-- This node's block for `stream.slot` on chain `c`, whose block's last set of shreds has root `chained`:
made from what of `stream.offered` may go in (and, with an intake, what comes before the stream's deadline),
at `at_` (nanoseconds; 0 for when it is done), with the footer's certificates `certs` (empty for none),
executed, and sent as it is made if the stream is live. Returns the block, as one waiting that has been
executed, and what executing it gave (`kept`: which of `stream.offered` went in; `stream`: the block as made,
its data shreds in `data`). -/
def lead (world : World) (c : Chain) (o0 : Options) (stream0 : Stream) (chained : ByteArray) (at_ : UInt64)
    (certs0 : ByteArray) : IO (Waiting × Executed) := do
  -- (nothing said of each block made)
  let o := { o0 with live := true, choose := true }
  -- its time: within what validators allow, after the parent's and at most twice the slots' time later
  -- (Agave's `nanosecond_time_bounds`)
  let parentClock ← ({ world with below := c.layers, top := Held.empty 16 } : World).get nanosecondClock
  let parentNs := if parentClock.lamports != 0 then Wire.u64 parentClock.data 0
    else c.machine.clock.unixTimestamp * 1000000000
  -- (no certificates: three absent ones)
  let certs := if certs0.size != 0 then certs0 else ((ByteArray.emptyWithCapacity 3).push 0 |>.push 0).push 0
  -- the transactions offered, the most fee for the block first
  let orderFrom ← if o0.timing then Sys.nowUs else pure 0
  let mut parsed : Array Tx.Transaction := Array.emptyWithCapacity stream0.offered.size
  let mut keys : Array UInt64 := Array.emptyWithCapacity stream0.offered.size
  for b in stream0.offered do
    let p := (Tx.parseAt b 0).1
    parsed := parsed.push p
    keys := keys.push (Leader.priority p)
  let mut offered : Array Tx.Transaction := Array.emptyWithCapacity parsed.size
  let mut raws : Array ByteArray := Array.emptyWithCapacity parsed.size
  let mut times : Array UInt64 := Array.emptyWithCapacity parsed.size
  for k in Leader.order keys do
    if h : k < parsed.size ∧ k < stream0.offered.size then
      offered := offered.push (parsed[k]'h.1)
      raws := raws.push (stream0.offered[k]'h.2)
      times := times.push (if ht : k < stream0.times.size then stream0.times[k] else 0)
  if o0.timing then
    IO.println s!"timing: slot {stream0.slot}: as its leader: {offered.size} transactions held, ordered in {((← Sys.nowUs) - orderFrom) / 1000} ms; started at {orderFrom}"
  -- the header goes out first, chained to the parent's last set
  let s0 := { stream0 with
    trace := o0.timing,
    parent := c.slot, root := chained, hash := c.latest, index := 0, offered := raws, times := times,
    low := parentNs + 1, high := parentNs + 2 * SlotTime.span c.manifest.regimes (c.slot + 1) stream0.slot }
  let s1 ← s0.cut (Block.header c.slot c.id) 0 false
  let block : Block.Contents := ⟨"", offered, Sha256.hash c.latest, ByteArray.empty, (if at_ != 0 then max s0.low (min at_ s0.high) else 0),
    certs, c.id, 0, 0⟩
  let w0 : Waiting := ⟨stream0.slot, c.slot, ByteArray.empty, stream0.version, Alpenglow.parse certs, true, block, true⟩
  let r ← step world c w0 o false (Array.emptyWithCapacity 0) (Array.emptyWithCapacity 0) s1 (Array.emptyWithCapacity 0) Ahead.none none true
  -- then the footer, with the bank hash, and the tick that ends the slot
  let s2 ← r.stream.cut (Block.footer r.chain.bankHash r.stream.time producer r.stream.certs) 64 false
  let (tick, _) := Block.entries s2.hash #[#[]]
  let s3 ← s2.cut tick 64 true
  let id := Block.id s3.data c.slot c.id
  let mut taken : Array Tx.Transaction := Array.emptyWithCapacity r.kept.size
  for k in r.kept do
    -- (those that came during the slot are not among `offered`; the block holds them by their bytes)
    if h : k < s3.offered.size then
      taken := taken.push (Tx.parseAt s3.offered[k] 0).1
  let made := { block with
    transactions := taken, blockhash := Sha256.hash r.stream.hash, bankHash := r.chain.bankHash, producedAt := r.stream.time }
  return ({ w0 with id := id, block := { made with certificates := r.stream.certs }, final := Alpenglow.parse r.stream.certs },
    { r with chain := { r.chain with id := id }, stream := s3 })

/-- Where each validator takes shreds, by identity, as the node's directory says: the address packed as
`ip <<< 16 ||| port`. -/
def shredBook (nodeIp : UInt32) (nodePort : UInt16) : IO (Array (ByteArray × UInt64)) := do
  let b ← RunBlock.httpGet nodeIp nodePort "/nodes.json"
  let mut out : Array (ByteArray × UInt64) := Array.emptyWithCapacity 4096
  let key := "\"identity\": ".toUTF8
  let mut at_ := RunBlock.findAt b key 0
  while at_ < b.size do
    let id := Base58.decode (RunBlock.jsonField b "identity" at_)
    let (ip, port) := RunBlock.parseAddr (RunBlock.jsonField b "shreds" at_)
    if id.size == 32 && ip != 0 && port != 0 then
      out := out.push (id, (ip.toUInt64 <<< 16) ||| port.toUInt64)
    at_ := RunBlock.findAt b key (at_ + 1)
  return out

/-- Position of `key` among `nodes` (their `vote` holds the identity), or `nodes.size`. -/
def positionOf (nodes : Array Snapshot.Voter) (key : ByteArray) : Nat := Id.run do
  for h : k in [0:nodes.size] do
    if nodes[k].vote == key then
      return k
  return nodes.size

def bytes32 (b : ByteArray) : ByteArray := if b.size == 32 then b else Sbpf.zeros ByteArray.empty 32

/-- Tells the vote service listening on `port` of something (see `--votes`); 0 is no vote service. -/
def tell (sock : UInt64) (port : UInt16) (event : ByteArray) : IO Unit := do
  if port != 0 then
    let _ ← Sys.sendTo sock 0x7F000001 port event

/-- That block `w` was executed, and whether its bank hash is the one its footer states. -/
def executedEvent (w : Waiting) (valid : Bool) : ByteArray :=
  ((ByteArray.emptyWithCapacity 82).push 1 ++ u64 w.slot ++ bytes32 w.id ++ u64 w.parent ++ bytes32 w.block.parentId).push (if valid then 1 else 0)

def finalEvent (c : Chain) : ByteArray := (ByteArray.emptyWithCapacity 41).push 2 ++ u64 c.slot ++ bytes32 c.id

def signersEvent (epoch : UInt64) : ByteArray := (ByteArray.emptyWithCapacity 9).push 3 ++ u64 epoch

/-- What a footer's reward certificates name: how many votes, of which slot. -/
def rewarding (c : Alpenglow.Certs) : String :=
  if c.rewardBits.size == 0 then "no rewards" else s!"rewards for {Alpenglow.namedTotal c} votes of slot {c.rewardSlot}"

/-- That this node is to lead the window from `slot` (the vote service then keeps the reward certificates of
its footers written: `rewardsFor`). -/
def leadEvent (slot : UInt64) : ByteArray := (ByteArray.emptyWithCapacity 9).push 4 ++ u64 slot


/-- The validators whose votes count in an epoch, in the order certificates name them (rank 0 first):
each one's vote account, identity, BLS key and stake (120 bytes). -/
def signersBytes (e : Snapshot.EpochStakes) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (120 * e.voters.size)
  for v in Alpenglow.ranks e.voters do
    b := b ++ v.vote ++ v.node ++ v.bls ++ u64 v.stake
  return b

/-- Writes the validators of `epoch` where the vote service reads them, and tells it. -/
def announce (sock : UInt64) (port : UInt16) (stateDir : String) (m : Snapshot.Manifest) (epoch : UInt64) : IO Unit := do
  if !(← Sys.writeFileAtomic s!"{stateDir}/replay/signers-{epoch}.bin" (signersBytes (stakesOf m epoch))) then
    fail s!"cannot write to {stateDir}/replay"
  tell sock port (signersEvent epoch)

/-- The tip after a look at the node's summary (`answer`, its `/summary.json`, empty if the look failed): the
summary's `tipSlot`, or the tip as it was if the look failed or the summary gave none. The tip only moves up:
taken as 0, it would ask the fetchers for nothing but the missing slot and tell the replay it is 0 slots behind. -/
def tipAfter (tip : UInt64) (answer : ByteArray) : UInt64 :=
  let seen := RunBlock.number (RunBlock.jsonField answer "tipSlot" 0)
  if seen > tip then seen else tip

/-- The slots to ask the fetchers for, lowest first: past `finalSlot` by at most 256, not held (`waiting`),
and either `missing` (the chain needs it next) or at least 16 behind the `tip` (the node should have had
it by now) and not known to have been skipped. -/
def wantedSlots (waiting : Array Waiting) (finalSlot missing tip : UInt64) : Array UInt64 := Id.run do
  let mut out : Array UInt64 := Array.emptyWithCapacity 256
  for s in [1:257] do
    let want := finalSlot + s.toUInt64
    if (want == missing || (want + 16 <= tip && !(skipped waiting want))) && waitingAt waiting want == Sbpf.notFound then
      out := out.push want
  return out

/-- Asks the fetchers for the `wanted` slots (`Asking.pick`), and counts the asks in `askSlot`, `askFirst` and
`fetch` (the `fetch` line). A fetcher that cannot be written to is gone, and given nothing more. -/
def askFetchers (a0 : Asking) (askFetcher : Array UInt64) (wanted : Array UInt64) (missing now : UInt64)
    (askSlot0 askFirst0 : Vector UInt64 4096) (fetch0 : Fetch) : IO (Asking × (Vector UInt64 4096) × (Vector UInt64 4096) × Fetch) := do
  let (sends, picked) := a0.pick wanted missing now
  let mut a := picked
  let mut askSlot := askSlot0
  let mut askFirst := askFirst0
  let mut fetch := fetch0
  for p in sends do
    let want := p.1
    let k := p.2
    let ix := want.toNat % 4096
    have hx : ix < 4096 := Nat.mod_lt _ (by decide)
    if hk : k < askFetcher.size then
      if !(← Sys.writeFully askFetcher[k] (u64 want)) then
        a := a.gone k want
        continue
    if askSlot[ix] == want then
      fetch := { fetch with again := fetch.again + 1 }
    else
      askSlot := askSlot.set ix want hx
      askFirst := askFirst.set ix now hx
      fetch := { fetch with asked := fetch.asked + 1 }
  return (a, askSlot, askFirst, fetch)

/-- How the executor is going, for the node to show (see `Export.json`); `phases`: where its time went since it
last said (`Phase.json`); `fetch`: what asking for missing blocks came to (`Fetch.json`). -/
def status (slot executed early certified tip savedSlot : UInt64) (stopped : Bool) (recent : Array Bool) (recentAt : UInt64)
    (phases fetch : String) : IO ByteArray := do
  -- of the last 1,000 blocks made final while this node was at the tip (not catching up), how many it had executed first
  let mut recentEarly := 0
  for b in recent do
    if b then recentEarly := recentEarly + 1
  return s!"\{\"slot\": {slot}, \"executed\": {executed}, \"early\": {early}, \"recentFinal\": {min recentAt recent.size.toUInt64}, \"recentEarly\": {recentEarly}, \"certificates\": {certified}, \"behind\": {if tip > slot then tip - slot else 0}, \"savedSlot\": {savedSlot}, \"at\": {← Sys.nowMs}, \"stopped\": {stopped}, \"phases\": {phases}, \"fetch\": {fetch}}".toUTF8

/-- Flags used to open a replay and the block options they select. The store supplies the
snapshot cache and the genesis file can supply a different slot-time regime. -/
structure ReplayOptions where
  block : Options
  stateDir : String
  blocksDir : String
  count : UInt64
  resume : Bool
  until_ : UInt64
  node : String
  fetchers : Nat
  votes : UInt16
  interpret : Bool
  /-- p-token natively (`--token-native`: `Sbpf.Machine.tokenNative`, 0 off, 1 on, 2 both ways) -/
  tokenNative : UInt64
  checkers : Nat
  certsAside : Bool
  checkCerts : Bool
  /-- (`--wake-on-spool`) with --live, wake when a block is saved in the spool rather than every 20 ms -/
  wake : Bool := false
  workerCount : Nat
  workerSpinUs : UInt64
  identityFile : String
  shadow : UInt64
  transactions : String
  genesisFile : String
  cacheMost : UInt64
  cacheCheck : Bool
  warmMost : UInt64
  /-- `--save-slices`: each save done a slice of at most this many microseconds at a time (0: at once, `Saving`) -/
  saveSlices : UInt64
  /-- `--save-every`: a save every this many blocks made final (0: as `World.full` and, with --live, the clock say) -/
  saveEvery : UInt64
  /-- `--keep-blocks`: where a block's file goes once a save has passed it, rather than deleted ("": deleted) -/
  keepBlocks : String
  /-- `--give-back`: the bytes of free blocks each of the allocator's larger classes keeps when memory is given back
  after a save, an epoch's turn and the end of its payout (`Alloc.giveBack`; `giveBackOff`: none is) -/
  giveBack : UInt64
  /-- `--stakes-cache`: the stake and vote accounts the epoch's turn reads kept in memory (`StakesCache`) -/
  stakesCache : Bool := false
  /-- `--pass-over-third`: as leader, the third slot of each window is passed over, the fourth made at once -/
  passOverThird : Bool := false
  /-- `--verified-record`: the workers' record of the programs that passed the verifier (`Verified`) -/
  verifiedRecord : Bool := false
  /-- `--shared-code`: the programs' machine code shared by this process and the workers (`Fast.codeShare`,
  `Sbpf.Program.translatedAs`) -/
  sharedCode : Bool := false
  /-- `--shared-code-most`: the bytes of shared machine code new programs may bring (`Jit.sharedMostOf`; 0:
  `Jit.sharedMost`) -/
  sharedCodeMost : UInt64 := 0
  /-- `--warm-programs`: the programs the workers hold written down at the end, and registered on each worker
  before the first block at the next start (`warmPrograms`) -/
  warmPrograms : Bool := false
  /-- `--warm-programs-fork`: those programs registered here, and the workers started after, sharing them
  (`warmHere`) -/
  warmFork : Bool := false
  /-- `--warm-code`: the runs of those programs' machine code translated written down at the end, and translated
  again by the workers as they start (`warmCodeShares`) -/
  warmCode : Bool := false

/-- Read replay's command line. Help finishes here before any files or processes are opened. -/
def parseOptions (args : Array String) : IO (Option ReplayOptions) := do
  let mut stateDir := ""
  let mut blocksDir := ""
  let mut count : UInt64 := 0
  let mut live := false
  let mut resume := false
  let mut until_ : UInt64 := 0
  let mut node := "127.0.0.1:9184"
  let mut fetchers := 24
  let mut votes : UInt16 := 0
  let mut lines := false
  -- for looking into a block that does not match: carry on from the block's own bank hash, so that what
  -- later blocks read of it (the slot hashes) is right and their transactions can still be compared (offline
  -- only: a run with --live must never build on a block whose bank hash differs)
  let mut follow := false
  let mut passOverThird := false
  -- say where each block's time went
  let mut timing := false
  let mut interpret := false
  let mut tokenNative : UInt64 := 0
  let mut checkCodes := false
  let mut checkers := 3
  -- (with --live: the certificates that make blocks final checked by a process of their own, `Prover`)
  let mut certsAside := false
  let mut wake := false
  let mut leaderIndex := false
  let mut leaderDeadline := false
  let mut checkCerts := false
  let mut workerCount := 0
  let mut workerSpinUs := Parallel.spinDefault
  let mut dispatch := 0
  let mut programCache := Parallel.programCacheDefault
  let mut rewardWorkers := 0
  let mut blake3Native := false
  let mut trace := Sbpf.notFound
  let mut cap : UInt64 := 0
  let mut traceSlot : UInt64 := 0
  let mut identityFile := ""
  let mut shadow : UInt64 := 0
  let mut transactions := ""
  let mut genesisFile := ""
  -- the account cache's bound in bytes (`AccountCache`; none given: `AccountCache.defaultMost`), and its check
  let mut cacheMost : UInt64 := 0xFFFFFFFFFFFFFFFF
  let mut cacheCheck := false
  let mut storeHints := false
  let mut stakesCache := false
  let mut verifiedRecord := false
  let mut sharedCode := false
  let mut sharedCodeMost : UInt64 := 0
  let mut warmPrograms := false
  let mut warmFork := false
  let mut warmCode := false
  let mut criticalPath := false
  let mut conflicts := false
  let mut mainStubs := false
  -- with --live: how many addresses of accounts in use a clean stop writes down, for the next start to read back
  -- into the cache before it follows (`warm`; 0: neither)
  let mut warmMost : UInt64 := 2000000
  let mut saveSlices : UInt64 := 0
  let mut saveEvery : UInt64 := 0
  let mut keepBlocks := ""
  let mut giveBack := giveBackOff
  let mut i := 2
  while i < args.size do
    let a := RunProgram.part args i
    if a == "--lines" then
      lines := true
      i := i + 1
    else if a == "--follow" then
      follow := true
      i := i + 1
    else if a == "--pass-over-third" then
      passOverThird := true
      i := i + 1
    else if a == "--timing" then
      timing := true
      i := i + 1
    else if a == "--interpret" then
      interpret := true
      i := i + 1
    else if a == "--check-precompiles" then
      checkCodes := true
      i := i + 1
    else if a == "--live" then
      live := true
      i := i + 1
    else if a == "--resume" then
      resume := true
      i := i + 1
    else if a == "--account-cache-check" then
      cacheCheck := true
      i := i + 1
    else if a == "--store-hints" then
      storeHints := true
      i := i + 1
    else if a == "--stakes-cache" then
      stakesCache := true
      i := i + 1
    else if a == "--verified-record" then
      verifiedRecord := true
      i := i + 1
    else if a == "--shared-code" then
      sharedCode := true
      i := i + 1
    else if a == "--warm-programs" then
      warmPrograms := true
      i := i + 1
    else if a == "--warm-programs-fork" then
      warmFork := true
      i := i + 1
    else if a == "--warm-code" then
      warmCode := true
      i := i + 1
    else if a == "--critical-path" then
      criticalPath := true
      i := i + 1
    else if a == "--conflicts" then
      conflicts := true
      i := i + 1
    else if a == "--main-program-stubs" then
      mainStubs := true
      i := i + 1
    else if a == "--certs-aside" then
      certsAside := true
      i := i + 1
    else if a == "--wake-on-spool" then
      wake := true
      i := i + 1
    else if a == "--leader-index" then
      leaderIndex := true
      i := i + 1
    else if a == "--leader-deadline" then
      leaderDeadline := true
      i := i + 1
    else if a == "--check-certs" then
      checkCerts := true
      i := i + 1
    else if a == "--help" then
      IO.print usage
      return none
    else if i + 1 >= args.size then
      fail s!"{a} needs a value\n{usage}"
      return none
    else
      let v := RunProgram.part args (i + 1)
      if a == "--state" then
        stateDir := v
      else if a == "--blocks" then
        blocksDir := v
      else if a == "--until" then
        until_ := RunBlock.number v
      else if a == "--node" then
        node := v
      else if a == "--fetchers" then
        fetchers := min (RunBlock.number v).toNat Asking.most
      else if a == "--votes" then
        votes := (RunBlock.number v).toUInt16
      else if a == "--workers" then
        workerCount := (RunBlock.number v).toNat
      else if a == "--worker-spin-us" then
        match RunProgram.number v with
        | some us => workerSpinUs := min us 60000000
        | none =>
          fail s!"--worker-spin-us takes a number of microseconds, not {v}"
          return none
      else if a == "--dispatch" then
        match RunProgram.number v with
        | some n =>
          if n > 15 then
            fail s!"--dispatch takes 0 to 15 (a sum of 1, 2, 4 and 8), not {v}"
            return none
          dispatch := n.toNat
        | none =>
          fail s!"--dispatch takes 0 to 15 (a sum of 1, 2, 4 and 8), not {v}"
          return none
      else if a == "--blake3" then
        if v == "native" then
          blake3Native := true
        else if v == "lean" then
          blake3Native := false
        else
          fail s!"--blake3 takes native or lean, not \"{v}\"\n{usage}"
          return none
      else if a == "--token-native" then
        if v == "off" then
          tokenNative := 0
        else if v == "on" then
          tokenNative := 1
        else if v == "shadow" then
          tokenNative := 2
        else
          fail s!"--token-native takes off, on or shadow, not \"{v}\"\n{usage}"
          return none
      else if a == "--shared-code-most" then
        -- (a number of MB, at least 1)
        match RunProgram.number v with
        | some mb =>
          if mb == 0 || mb > 0xFFFFFFFFFFF then
            fail s!"--shared-code-most takes 1 to {0xFFFFFFFFFFF} MB, not {v}\n{usage}"
            return none
          sharedCodeMost := 1048576 * mb
        | none =>
          fail s!"--shared-code-most needs a number of MB, not \"{v}\"\n{usage}"
          return none
      else if a == "--program-cache" then
        -- (a number of MB, 0 for no bound: anything else is refused, not taken as 0)
        match RunProgram.number v with
        | some mb =>
          if mb > 0xFFFFFFFFFFF then
            fail s!"--program-cache {v}: more MB than there can be\n{usage}"
            return none
          programCache := 1048576 * mb
        | none =>
          fail s!"--program-cache needs a number of MB (0: no bound), not \"{v}\"\n{usage}"
          return none
      else if a == "--reward-workers" then
        match RunProgram.number v with
        | some n =>
          if n > splitMost.toUInt64 then
            fail s!"--reward-workers takes 0 to {splitMost}, not {v}\n{usage}"
            return none
          rewardWorkers := n.toNat
        | none =>
          fail s!"--reward-workers needs a number of processes (0: none), not \"{v}\"\n{usage}"
          return none
      else if a == "--signatures" then
        checkers := (RunBlock.number v).toNat
      else if a == "--count" then
        count := RunBlock.number v
      else if a == "--trace" then
        trace := (RunBlock.number v).toNat
      else if a == "--cap" then
        cap := RunBlock.number v
      else if a == "--at" then
        traceSlot := RunBlock.number v
      else if a == "--identity" then
        identityFile := v
      else if a == "--shadow" then
        shadow := RunBlock.number v
      else if a == "--transactions" then
        transactions := v
      else if a == "--genesis" then
        genesisFile := v
      else if a == "--save-slices" then
        match RunProgram.number v with
        | some us => saveSlices := min us 1000000
        | none =>
          fail s!"--save-slices takes a number of microseconds, not {v}"
          return none
      else if a == "--save-every" then
        match RunProgram.number v with
        | some n => saveEvery := n
        | none =>
          fail s!"--save-every takes a number of blocks, not {v}"
          return none
      else if a == "--keep-blocks" then
        keepBlocks := v
      else if a == "--give-back" then
        if v == "off" then
          giveBack := giveBackOff
        else
          match RunProgram.number v with
          | some mb =>
            if mb > 1048576 then
              fail s!"--give-back {v}: more MiB than any machine has"
              return none
            giveBack := mb * 1048576
          | none =>
            fail s!"--give-back takes a number of MiB, or off, not {v}"
            return none
      else if a == "--warm" then
        warmMost := if RunBlock.number v > 100000000 then 100000000 else RunBlock.number v
      else if a == "--account-cache" then
        match RunProgram.number v with
        | some gb =>
          if gb > 1048576 then
            fail s!"--account-cache {v}: more GiB than any machine has"
          cacheMost := gb * 1073741824
        | none => fail s!"--account-cache takes a number of GiB, not {v}"
      else
        fail s!"unknown option {a}\n{usage}"
      i := i + 2
  if live && follow then
    fail "--follow is not for --live: a live run never builds on a block whose bank hash differs from the one its footer states"
    return none
  if stateDir == "" || blocksDir == "" then
    fail usage
  -- (BLAKE3's own code, put where it can run now: before the workers are started, which take it as it is)
  let blake3 := if blake3Native then Blake3.nativeEntry else 0
  if blake3Native then
    IO.println (if blake3 != 0 then "blake3       BLAKE3 1.8.9's AVX-512 code (--blake3 native)"
      else "blake3       --blake3 native, but this processor has no AVX-512 (or no code can be run here): the Lean code")
  let block : Options := {
    live := live, lines := lines, timing := timing, follow := follow, leaderIndex := leaderIndex,
    leaderDeadline := leaderDeadline,
    trace := trace, traceSlot := traceSlot, cap := cap, choose := false,
    stopFile := if live then s!"{blocksDir}/replay.json" else "",
    snapshot := StatusCache.empty, genesis := SlotTime.legacy,
    dispatch := dispatch, programCache := programCache, rewardWorkers := rewardWorkers, checkCodes := checkCodes,
    blake3 := blake3, storeHints := storeHints, criticalPath := criticalPath, conflicts := conflicts, mainStubs := mainStubs }
  let replay : ReplayOptions := {
    block := block, stateDir := stateDir, blocksDir := blocksDir, count := count,
    resume := resume, until_ := until_, node := node, fetchers := fetchers, votes := votes,
    interpret := interpret, tokenNative := tokenNative, checkers := checkers, certsAside := certsAside, checkCerts := checkCerts, wake := wake,
    workerCount := workerCount, workerSpinUs := workerSpinUs, identityFile := identityFile,
    shadow := shadow, transactions := transactions, genesisFile := genesisFile,
    cacheMost := cacheMost, cacheCheck := cacheCheck, warmMost := warmMost, saveSlices := saveSlices, saveEvery := saveEvery,
    keepBlocks := keepBlocks, giveBack := giveBack, stakesCache := stakesCache, passOverThird := passOverThird,
    verifiedRecord := verifiedRecord, sharedCode := sharedCode,
    sharedCodeMost := sharedCodeMost, warmPrograms := warmPrograms,
    warmFork := warmFork, warmCode := warmCode }
  return some replay

/-- With --live, `line` added to STATE/replay/children.tmp (`first`: the file started anew with it), which `run`
renames to STATE/replay/children once every process that stays is started: "main PID", then "PID ROLE" for each,
as it is started (s0... the signature checkers, w0... the workers, hash the one hashing accounts aside, prover the
one checking certificates, f0... the fetchers), for what samples or profiles them by role
(deploy/ec2/step2-follow.sh). Nothing depends on it here: a file that cannot be written is left out. -/
def noteChild (stateDir line : String) (first : Bool) : IO Unit := do
  let fd ← Sys.openFile s!"{stateDir}/replay/children.tmp" (if first then 0x241 else 0x441)
  if !(Sys.isErr fd) then
    let _ ← Sys.writeFully fd s!"{line}\n".toUTF8
    Sys.close fd

/-- The processes that run transactions (`Parallel.workerFrom`, each starting with the programs `start` holds),
`count` of them, and one more, which hashes accounts as each block goes (see `step`): the workers, and their
processes. Each closes the executor's ends of its pipes to the processes that check signatures (`asks`,
`hears`) first. -/
def startWorkers (count : Nat) (stateDir : String) (opts : ReplayOptions) (live : Bool) (recordFile : String)
    (asks hears : Array UInt64) (start : Sbpf.Machine) (aheadEntries : Array WarmCode.Entry) (shares : Array (Array Nat))
    : IO (Array Parallel.Worker × Array UInt64) := do
  let mut workers : Array Parallel.Worker := Array.emptyWithCapacity 32
  let mut pids : Array UInt64 := Array.emptyWithCapacity 33
  -- (every answer ring wakes the one waiter the executor sleeps on)
  let waiter ← Ipc.Waiter.create
  for wi in [0:count + 1] do
    -- (an earlier process's files: its usage would be counted as this one's, and its `mem` line shown as
    -- this worker's until it writes one)
    Sys.unlink s!"{stateDir}/replay/programs-{wi}.bin"
    Sys.unlink (Parallel.memFileOf s!"{stateDir}/replay/programs-{wi}.bin")
    let ask ← Ipc.Ring.createLazy (Parallel.slotsOf opts.block.dispatch) (Parallel.messageMost + 4096) (← Ipc.Waiter.create)
    let hear ← Ipc.Ring.createLazy (Parallel.slotsOf opts.block.dispatch) (Parallel.messageMost + 4096) waiter
    let pid ← Sys.fork
    if pid == 0 then
      Sys.dieWithParent
      for fd in asks do
        Sys.close fd
      for fd in hears do
        Sys.close fd
      Parallel.workerAhead start ask hear s!"{stateDir}/replay/programs-{wi}.bin" opts.workerSpinUs opts.block.blake3 recordFile
        aheadEntries (if h : wi < shares.size then shares[wi] else #[])
      Sys.exit 0
    if Sys.isErr pid then
      fail "cannot start a process to run transactions"
    if live then
      noteChild stateDir s!"{pid} {if wi == count then "hash" else s!"w{wi}"}" false
    pids := pids.push pid
    workers := workers.push ⟨ask, hear, Array.emptyWithCapacity 64, Parallel.indexOf (Array.emptyWithCapacity 0), Array.emptyWithCapacity 64,
      Array.emptyWithCapacity 4, false, pid, Array.emptyWithCapacity 0⟩
  return (workers, pids)

/-- `--warm-programs-fork`: the programs at `keys` (of the upgradeable loader, as the store has them) registered in
`m0`, in full (with a record, `recordFile` not "", as the workers register them: `Verified`), before the
workers are started from it. At most what a worker keeps (`budget`: three quarters of it). Returns the machine,
the programs registered, and the line that says what was done. -/
def warmHere (world : World) (m0 : Sbpf.Machine) (keys : Array ByteArray) (budget : UInt64) (recordFile : String)
    : IO (Sbpf.Machine × Array ByteArray × String) := do
  let started ← Sys.monoMs
  let goal := if budget == 0 then 0xFFFFFFFFFFFFFFFF else budget / 4 * 3
  let mut record ← if recordFile != "" then Verified.load recordFile else pure Verified.Record.empty
  let fd0 ← if recordFile != "" then Sys.openFile recordFile 0x441 else pure 0
  let fd := if Sys.isErr fd0 then 0 else fd0
  let mut machine := m0
  let mut code : UInt64 := 0
  let mut registered : Array ByteArray := Array.emptyWithCapacity keys.size
  let mut readMs : UInt64 := 0
  let mut hereMs : UInt64 := 0
  for key in keys do
    if key.size == 32 then
      let reading ← Sys.monoMs
      let a ← world.get key
      if a.owner == Sbpf.loaderId && Sbpf.loaderKind a == 2 && a.data.size >= 36 then
        let holder ← world.get (a.data.extract 4 36)
        readMs := readMs + ((← Sys.monoMs) - reading)
        if holder.data.size > 45 && Wire.u32 holder.data 0 == 3 && code + holder.data.size.toUInt64 <= goal then
          let here ← Sys.monoMs
          let bank : Bank.Bank := ⟨machine, #[a, holder], ByteArray.empty, machine.lamportsPerSignature⟩
          if fd != 0 then
            let (b, passed) := bank.withProgramsRecorded #[key] true record
            machine := b.machine
            for id in passed do
              record := record.add id
              let _ ← Sys.write fd (Verified.entry id)
          else
            machine := (bank.withPrograms #[key] true).machine
          hereMs := hereMs + ((← Sys.monoMs) - here)
          code := code + holder.data.size.toUInt64
          registered := registered.push key
      else
        readMs := readMs + ((← Sys.monoMs) - reading)
  if fd != 0 then
    Sys.close fd
  let done ← Sys.monoMs
  return (machine, registered, s!"programs     warmed {registered.size} programs of {keys.size} ({code / 1048576} MB of code) here, before the workers were started, in {done - started} ms: read in {readMs} ms, registered in {hereMs} ms")

/-- `--warm-code`: where the runs of the warm programs' machine code are written down (`WarmCode`). -/
def warmCodeFile (dir : String) : String := s!"{dir}/warm-code.bin"

/-- `--warm-code`: the entries of the file at `path` of programs `m` has registered, shared out among `count`
workers, which check their share and translate its runs a step at a time whenever they have nothing else to do
(`Parallel.workerAhead`): the entries, each worker's share, and a line saying what was done. -/
def warmCodeShares (m : Sbpf.Machine) (path : String) (count : Nat)
    : IO (Array WarmCode.Entry × Array (Array Nat) × String) := do
  let started ← Sys.monoMs
  let (why, file) ← Sys.readFileOrWhy path 0x10000000
  let entries := if why == 0 then WarmCode.decode file else #[]
  let (shares, runs) := WarmCode.shareRegistered m entries count
  let mut programs : UInt64 := 0
  for share in shares do
    programs := programs + share.size.toUInt64
  let finished ← Sys.monoMs
  let none := if why != 0 || file.size == 0 then " (no file)" else if entries.size == 0 then " (a file that is not one: none taken)" else ""
  return (entries, shares, s!"programs     code to translate ahead for {programs} programs of {entries.size}{none}: {runs} runs, shared out to {count} workers, which check them and translate them as they start and between their work; read in {finished - started} ms")

/-- `--warm-code`: the file of the runs translated in the stretches the processes share, for the programs at `keys`
(those registered in `m` with their code; the others, not registered or only as versions, registered here as
`warmHere` does, to be looked for: `WarmCode.toRegister`). -/
def warmCodeOf (world : World) (m : Sbpf.Machine) (keys : Array ByteArray) (recordFile : String) : IO ByteArray := do
  -- (with --main-program-stubs this process holds most programs only as versions: registered again here, with
  -- their code, or none of their stretches would be found)
  let missing := WarmCode.toRegister m keys
  let mut m2 := m
  if missing.size != 0 then
    let (m3, _, _) ← warmHere world m missing 0 recordFile
    m2 := m3
  let mut entries : Array WarmCode.Entry := Array.emptyWithCapacity keys.size
  for key in keys do
    let i := m2.find key
    if h : i < m2.programs.size then
      let e := WarmCode.entryOf m2.programs[i] key
      if e.pcs.size != 0 then
        entries := entries.push e
  return WarmCode.encode entries

-- (the loop is long: official Lean's compiler needs more than the default heartbeats for it, and more than the
-- default depth of recursion for its last decisions)
set_option maxHeartbeats 400000 in
set_option maxRecDepth 1024 in
/-- Open the state and execute the requested blocks with the parsed replay flags. -/
def run (opts : ReplayOptions) : IO Unit := do
  let live := opts.block.live
  let timing := opts.block.timing
  let stateDir := opts.stateDir
  let blocksDir := opts.blocksDir
  -- (where the blocks a save passes go, `--keep-blocks`: there before the first save)
  if opts.keepBlocks != "" then
    Sys.mkdir opts.keepBlocks
  let mut count := opts.count
  let resume := opts.resume
  let node := opts.node
  let fetchers := opts.fetchers
  let votes := opts.votes
  let mut checkers := opts.checkers
  let mut workerCount := opts.workerCount
  let identityFile := opts.identityFile
  let shadow := opts.shadow
  -- (`--pass-over-third`: whether the block to make next is the fourth of a window whose third is passed over)
  let mut passing := false
  let transactions := opts.transactions
  let genesisFile := opts.genesisFile
  let cacheMost := opts.cacheMost
  let warmMost := opts.warmMost
  -- how long the genesis made slots (`SlotTime.genesis`): mainnet's, 400 ms, unless given
  let mut genesisTicks : UInt64 := 0
  let mut genesis := opts.block.genesis
  if genesisFile != "" then
    let (why, file) ← Sys.readFileOrWhy genesisFile (0x4000000 + 1)
    if why != 0 || file.size > 0x4000000 then
      fail s!"cannot read the genesis {genesisFile}{if why != 0 then s!" (error {why})" else ": over 64 MiB"}"
      return
    let (wrong, ticks, r) := SlotTime.genesis file
    if wrong != "" then
      fail s!"the genesis {genesisFile}: {wrong}"
      return
    genesisTicks := ticks
    genesis := r
  -- (with --live the blocks' signatures were checked by whoever saved them: the checkers only work out what
  -- the signature-checking programs' instructions find)
  let checkSignatures := !live && checkers != 0
  if !live && count == 0 then
    count := 1
  -- (with --live, a stop is said where the node finds the executor's status, with its reason)
  let stopFile := opts.block.stopFile
  -- (with --live, SIGTERM and SIGINT stop it at the next block's boundary, with the state saved as the
  -- periodic save saves it: held back from here, so that the processes forked below hold them back too and a
  -- stop sent to the process group is this process's to act on; a second one, during the save, waits)
  if live then
    Sys.holdStopSignals
  -- (with --live, each process started below that stays is written down as it is started: `noteChild`)
  if live then
    Sys.mkdir s!"{stateDir}/replay"
    noteChild stateDir s!"main {← Sys.getpid}" true
  -- ---- the processes that check signatures, started before there is much to copy
  let mut askChecker : Array UInt64 := Array.emptyWithCapacity checkers
  let mut hearChecker : Array UInt64 := Array.emptyWithCapacity checkers
  -- (the slot the checkers were last asked of ahead, `askChecks`: 0 for none)
  let mut checksAsked : UInt64 := 0
  if checkers > 16 then
    checkers := 16
  if checkers != 0 then
    Sys.ignoreBrokenPipes
    for w in [0:checkers] do
      let (requests, ask) ← Sys.pipe
      let (hear, answers) ← Sys.pipe
      let pid ← Sys.fork
      if pid == 0 then
        Sys.dieWithParent
        Sys.close ask
        Sys.close hear
        for fd in askChecker do
          Sys.close fd
        signatureWorker blocksDir w checkers (workerCount == 0) checkSignatures requests answers
        Sys.exit 0
      if Sys.isErr pid then
        fail "cannot start a process to check signatures"
      if live then
        noteChild stateDir s!"{pid} s{w}" false
      Sys.close requests
      Sys.close answers
      askChecker := askChecker.push ask
      hearChecker := hearChecker.push hear
  -- ---- the processes that run transactions (`Parallel`), started before there is much to copy
  let mut workers : Array Parallel.Worker := Array.emptyWithCapacity 32
  -- (their pids, for their major page faults: `faultsOf`)
  let mut workerPids : Array UInt64 := Array.emptyWithCapacity 33
  if workerCount > 32 then
    workerCount := 32
  -- (with --verified-record, the file the workers read their record from and add to: `Verified`)
  let recordFile := s!"{stateDir}/replay/verified.bin"
  let recording ← if workerCount != 0 && opts.verifiedRecord then do
      Sys.mkdir s!"{stateDir}/replay"
      Verified.prepare recordFile
    else pure false
  if workerCount != 0 && opts.verifiedRecord && !recording then
    IO.eprintln s!"leansol replay: cannot write {recordFile}: the workers verify every program they read"
  -- (with --shared-code, the memory for machine code made now, so that the workers forked below share it, and
  -- with it the programs' code: `Sbpf.Program.translatedAs`)
  if workerCount != 0 && opts.sharedCode then
    let dir := Fast.codeShare Jit.sharedEntries
    if dir == 0 then
      IO.eprintln "leansol replay: cannot share machine code here: each process translates the programs it runs"
    else if opts.sharedCodeMost != 0 && Fast.codeSwap (dir + 8) 0 opts.sharedCodeMost != 0 then
      IO.eprintln "leansol replay: cannot set --shared-code-most: new programs may bring the default"
  -- (with --warm-programs-fork and programs to warm: started later, once those are registered here, `warmHere`)
  let warmPath := s!"{stateDir}/{if live then "live" else "replay"}/warm-programs.bin"
  let (warmWhy, warmFile) ← if workerCount != 0 && opts.warmPrograms && opts.warmFork then Sys.readFileOrWhy warmPath 1048576
    else pure ((1 : UInt64), ByteArray.empty)
  let warmKeys := Parallel.warmProgramKeys warmFile
  let forkLate := warmWhy == 0 && warmKeys.size != 0
  if workerCount != 0 && !forkLate then
    let (started, pids) ← startWorkers workerCount stateDir opts live (if recording then recordFile else "") askChecker hearChecker
      (Sbpf.Machine.create ⟨0, 0, 0, 0, 0⟩ 200000) #[] #[]
    workers := started
    workerPids := pids
  -- ---- with --live --certs-aside, and without --live when certificates are checked (`--signatures`): the
  -- process that checks finality certificates (`Prover`)
  let mut prover := Prover.none_
  if (live && opts.certsAside) || checkSignatures then
    prover ← Prover.start 16777216
    if !prover.on then
      fail "cannot start a process to check certificates"
    if live then
      noteChild stateDir s!"{prover.pid} prover" false
  let mut signaturesChecked : UInt64 := 0
  -- (the certificates whose check decided: the process's answers taken, and those checked here)
  let mut certsByProcess : UInt64 := 0
  let mut certsHere : UInt64 := 0
  let mut signaturesBad : UInt64 := 0
  -- ---- the state
  let state ← Sys.readFile s!"{stateDir}/state.json" 65536
  let shardCount := (RunBlock.number (RunBlock.jsonField state "shards" 0)).toNat
  let seedBytes := Hex.decode (RunBlock.jsonField state "seed" 0)
  if shardCount == 0 || seedBytes.size != 8 || RunBlock.jsonField state "format" 0 != "2" then
    fail s!"{stateDir} holds no store this version can read"
  let seed := Wire.u64 seedBytes 0
  let mut shards : Array Accounts.Shard := Array.emptyWithCapacity shardCount
  for id in [0:shardCount] do
    let shard ← Accounts.Shard.openRead stateDir id seed
    if shard.failed then
      fail s!"cannot open shard {id} of {stateDir}"
    shards := shards.push shard
  let mfd ← Sys.openFile s!"{stateDir}/manifest.bin" 0
  let mut manifest := Snapshot.parse (← Sys.readAt mfd 0 (← Sys.fileSize mfd).toNat)
  Sys.close mfd
  if manifest.error != "" then
    fail s!"{stateDir}/manifest.bin: {manifest.error}"
  if manifest.ltHash.size < 2048 then
    fail s!"{stateDir}/manifest.bin records no lattice hash"
    return
  -- ---- the chain as the snapshot left it, or with --live as an earlier run saved it (see `checkpoint`)
  let mut slot := manifest.slot
  let mut bankHash := manifest.hash
  let mut sum := LtHash.ofBytes manifest.ltHash
  let mut latest := manifest.blockhash
  let mut supply := manifest.capitalization
  let mut height := manifest.blockHeight
  let mut lamportsPerSignature := manifest.lamportsPerSignature
  let mut signatures := manifest.signatureCount
  -- (the manifest keeps the recent blockhashes in no order, each with its number)
  let mut recent := ByteArray.emptyWithCapacity (40 * 512)
  for back in [0:151] do
    for k in [0:manifest.queue.size / 56] do
      if Wire.u64 manifest.queue (56 * k + 40) + 150 == manifest.lastHashIndex + back.toUInt64 then
        recent := recent ++ manifest.queue.extract (56 * k) (56 * k + 32)
  let dir := s!"{stateDir}/{if live then "live" else "replay"}"
  Sys.mkdir dir
  -- (what was saved is read failing closed, before anything is written: a bank.bin that is there but cannot be
  -- read, or is damaged, is never taken for none, which would start from the snapshot over the log of changes;
  -- see `Resume`)
  let livePath := s!"{stateDir}/live"
  let (bankWhy, saved) ← if live || resume then Sys.readFileOrWhy s!"{livePath}/bank.bin" (Resume.bankMost + 1) else pure (2, ByteArray.empty)
  let (logWhy, logSize) ← if live || resume then Sys.sizeOrWhy (Accounts.Shard.path livePath "accounts" 0) else pure (2, 0)
  -- (a bank.bin of the older form, without its bank's lamports a signature and signatures, only where the cluster's
  -- fee rate governor leaves no doubt what they were: `Resume.legacyFee`)
  let (wrong, resumed) := Resume.bankStartUnder (FeeRate.ofBytes manifest.governor) live resume bankWhy saved logWhy logSize
  if wrong != "" then
    fail s!"{livePath} {wrong}: not going on from it"
    return
  -- (a state saved on this store is of its snapshot's slot or later: one of before was saved on another
  -- snapshot, which one loaded since has replaced)
  if resumed && Wire.u64 saved 8 < manifest.slot then
    fail s!"{livePath}/bank.bin is of slot {Wire.u64 saved 8}, before the snapshot of slot {manifest.slot} the store holds: it was saved on another snapshot; not going on from it"
    return
  let current := resumed && saved.extract 0 8 == Resume.bankMagic
  -- (the log of changes: the one --live keeps, or a new one, over that one if resuming; with --live and nothing
  -- saved, a new one only where there is none, or an empty one)
  let opened ← if live && resumed then Accounts.Shard.reopen livePath 0 seed (Wire.u64 saved 16) live
    else if live then Accounts.Shard.createEmpty dir 0 seed
    else Accounts.Shard.create dir 0 seed
  -- (its index, never written, doubles a part at a time: a save that doubles it does not wait for all of it)
  let written := { opened with gradual := true }
  let mut logs : Array Accounts.Shard := #[written]
  if resumed && !live then
    logs := logs.push (← Accounts.Shard.reopen livePath 0 seed (Wire.u64 saved 16) live)
  for log in logs do
    if log.failed then
      fail s!"cannot open the log of changes in {dir}{if resumed then s!" (bank.bin says it is {Wire.u64 saved 16} bytes long)" else ""}"
  if resumed then
    slot := Wire.u64 saved 8
    bankHash := saved.extract 24 56
    latest := saved.extract 56 88
    sum := LtHash.ofBytes (saved.extract 88 2136)
    supply := Wire.u64 saved 2136
    height := Wire.u64 saved 2144
    lamportsPerSignature := if current then Wire.u64 saved 2152 else (Resume.legacyFee (FeeRate.ofBytes manifest.governor)).2
    signatures := if current then Wire.u64 saved 2160 else 0
    recent := saved.extract (if current then 2168 else 2152) saved.size
  -- the status cache, so a received block with a transaction processed before is found dead from its first
  -- block on (`StatusCache`): going on from a saved state, the chain's own of its last 151 blocks, saved with it;
  -- from the snapshot, the snapshot's, of the slots before it (Agave's `StatusCache::append`)
  let mut processed0 : Array (Array UInt64) := Array.emptyWithCapacity 151
  let mut snapshotCache := opts.block.snapshot
  if resumed then
    let (why, file) ← Sys.readFileOrWhy s!"{livePath}/processed-{slot}.bin" (0x8000000 + 1)
    let (wrong, kept) := Resume.processedOf slot why file 0x8000000
    if wrong != "" then
      fail s!"{livePath} {wrong}: not going on from it"
      return
    processed0 := kept
    IO.println s!"status cache {kept.size} blocks, from {livePath}/processed-{slot}.bin"
  else
    let (why, file) ← Sys.readFileOrWhy s!"{stateDir}/status_cache.bin" (0x10000000 + 1)
    let (wrong, cache) := Resume.statusCacheOf why file 0x10000000
    if wrong != "" then
      fail s!"{stateDir} {wrong}: not going on without the transactions the snapshot's last slots processed"
      return
    snapshotCache := cache
    let (keys, hashes) := StatusCache.size cache
    IO.println s!"status cache {keys} keys under {hashes} blockhashes, from the snapshot"
  let memTotal ← AccountCache.memTotal
  let mut most ← if cacheMost == 0xFFFFFFFFFFFFFFFF then AccountCache.defaultMost else pure cacheMost
  -- (one given that the machine cannot hold is refused; one over half its memory is cut to half)
  if memTotal != 0 && most > memTotal then
    fail s!"--account-cache {cacheMost / 1073741824}: the machine has only {memTotal / 1073741824} GiB"
  if memTotal != 0 && most > memTotal / 2 then
    IO.println s!"account cache: {most / 1073741824} GiB is more than half the machine's {memTotal / 1073741824} GiB: {memTotal / 2 / 1073741824} GiB at most"
    most := memTotal / 2
  let cache ← AccountCache.create most opts.cacheCheck
  IO.println s!"account cache {cache.most / 1048576} MB at most{if opts.cacheCheck then ", every account found there checked against the store" else ""}"
  let mut world : World := ⟨shards, logs, Held.empty heldSlots, Array.emptyWithCapacity 0, Held.empty 1024, ByteArray.empty, cache, Held.empty 1⟩
  -- (a snapshot taken while an epoch's stake rewards are being paid: what is still owed is not known here)
  if !resumed then
    let payout := Resume.payoutAtStart (← world.get Sbpf.epochRewardsSysvar).data
    if payout != "" then
      fail s!"the snapshot of slot {manifest.slot} {payout}"
      return
  -- the stake rewards of the epoch that ended, while they are being paid (see `turn`)
  let mut owing := ByteArray.empty
  let mut owingFrom : Array UInt64 := Array.emptyWithCapacity 0
  if resumed then
    let (keysWhy, keysFile) ← Sys.readFileOrWhy s!"{livePath}/stake-keys.bin" (0x10000000 + 1)
    let (keysWrong, keys) := Resume.stakeKeysOf keysWhy keysFile 0x10000000
    if keysWrong != "" then
      fail s!"{livePath} {keysWrong}: not going on from it"
      return
    world := { world with stakeKeys := keys }
    -- the stakes of the epochs a run in the saved slot's epoch works with that the snapshot does not record,
    -- each read by its number (each epoch's turn wrote the next one's, `stakes-EPOCH.bin`): the epoch's own
    -- and the next's (certificates, the stake programs see, the next turn), and the one before's (certificates
    -- of its last blocks). Only those: a state many epochs past its snapshot reads three files, not one for each
    -- turn. One that is missing stops it, as going on would check certificates against no validators; only
    -- the epoch before may be absent, when it is older than the snapshot's newest (no file was ever written)
    let mut known := manifest.epochStakes
    let mut newest : UInt64 := 0
    for e in known do
      if e.epoch > newest then
        newest := e.epoch
    let now := epochOf manifest slot
    let needed : Array UInt64 := if now == 0 then #[now, now + 1] else #[now - 1, now, now + 1]
    for e in needed do
      if (LeaderSchedule.inSnapshot known e).isNone then
        let (stakesWhy, stakesFile) ← Sys.readFileOrWhy s!"{livePath}/stakes-{e}.bin" (0x1000000 + 1)
        let (stakesWrong, there) := Resume.stakesOf e stakesWhy stakesFile 0x1000000
        if stakesWrong != "" then
          fail s!"{livePath} {stakesWrong}: not going on from it"
          return
        if there then
          known := known.push (Snapshot.EpochStakes.ofBytes stakesFile)
        else if e >= now || e > newest then
          fail s!"{livePath}/stakes-{e}.bin is missing: the stakes of epoch {e}, which a run in slot {slot} (epoch {now}) needs: not going on from it"
          return
    manifest := { manifest with epochStakes := known }
    let record := (← world.get Sbpf.epochRewardsSysvar).data
    if Wire.u8 record 80 == 1 then
      let (rewardsWhy, file) ← Sys.readFileOrWhy s!"{livePath}/rewards.bin" (0x10000000 + 1)
      let rewardsWrong := Resume.rewardsOf rewardsWhy file 0x10000000 record
      if rewardsWrong != "" then
        fail s!"{livePath} {rewardsWrong}: not going on from it"
        return
      let parts := Resume.rewardsParts file
      owingFrom := parts.1
      owing := parts.2
  -- the features the accounts say are on (`Features`): whatever has turned on since the snapshot changes
  -- inflation as it did then, and one whose rules this client does not have yet stops it
  let featureSlots := Features.slots (← featureAccounts world) slot
  let features := Features.setOf featureSlots
  if features &&& Features.missing != 0 then
    stopAt stopFile slot s!"the chain has turned on features this client does not have the rules of yet: {Features.names (features &&& Features.missing)}"
  let unknown := Features.laterOn (← laterAccounts world) false
  if unknown != "" then
    stopAt stopFile slot s!"the chain has turned on features this client does not know the rules of: {unknown}"
  -- how long slots last: the regime the manifest has, and those the slot-time features bring (`SlotTime`);
  -- (once one is in force, what came before is genesis's: `--genesis`, or else 400 ms, mainnet's, as any
  -- cluster made with the defaults. Asked at the snapshot's slot: a run that resumes later has the snapshot's
  -- manifest, and the features since. A bank keeps its genesis's ticks a slot: a genesis with others is
  -- another cluster's.)
  if genesisTicks != 0 && genesisTicks != manifest.ticksPerSlot then
    stopAt stopFile slot s!"the genesis {genesisFile} makes slots of {genesisTicks} ticks, but this cluster's have {manifest.ticksPerSlot}: it is another cluster's"
  if genesisFile != "" then
    IO.println s!"genesis      slots of {genesis.ns / 1000000} ms ({genesis.ns} ns), by {genesisFile}"
  let regimes ← slotRegimes genesis world manifest
  let now := SlotTime.at_ regimes manifest.slot
  if now.ns != manifest.nsPerSlot || now.perYear != manifest.perYear then
    stopAt stopFile slot s!"slots last {manifest.nsPerSlot} ns here, by the manifest, but {now.ns} ns by the features: this client cannot tell how long they lasted before"
  manifest := { manifest with regimes := regimes }
  -- when inflation started, by the features (on mainnet, the first slot of epoch 149)
  manifest := { manifest with inflationFrom := ← inflationFromIn world manifest }
  IO.println s!"inflation    counted from slot {manifest.inflationFrom}"
  manifest := { manifest with inflation := inflationAfter manifest featureSlots manifest.slot }
  let machine := { Sbpf.Machine.create ⟨0, 0, 0, 0, 0⟩ 200000 with interpret := opts.interpret, tokenNative := opts.tokenNative, features := features }
  -- the last block known to be final, and the blocks executed since that are not yet known to be
  let mut final : Chain := ⟨slot, ByteArray.empty, 0, ByteArray.empty, bankHash, sum, latest, recent, supply, height, machine, manifest,
    LeaderSchedule.table manifest 1, LeaderSchedule.table manifest 2, Array.emptyWithCapacity 0, 0, owing, owingFrom, Array.emptyWithCapacity 0,
    processed0, lamportsPerSignature, signatures, Array.emptyWithCapacity 0, Array.emptyWithCapacity 0⟩
  let mut tree : Array Chain := Array.emptyWithCapacity 16
  IO.println s!"state        slot {slot}, bank hash {Base58.encode bankHash}"
  -- ---- with --live: the processes that fetch missing blocks
  let mut askFetcher : Array UInt64 := Array.emptyWithCapacity fetchers
  -- (and each one's process, to see one that has ended: its slots then go to the others)
  let mut fetcherPid : Array UInt64 := Array.emptyWithCapacity fetchers
  -- (what the fetchers report, each slot as they are through with it: one pipe they all write to)
  let (fetchDone, fetchReports) ← if live then Sys.pipe else pure (0, 0)
  if live then
    Sys.ignoreBrokenPipes
    let leaders := LeaderSchedule.table manifest 0
    for k in [0:fetchers] do
      let (requests, ask) ← Sys.pipe
      let pid ← Sys.fork
      if pid == 0 then
        Sys.dieWithParent
        Sys.close ask
        Sys.close fetchDone
        for fd in askFetcher do
          Sys.close fd
        fetcher blocksDir node leaders requests k fetchReports
        Sys.exit 0
      if Sys.isErr pid then
        fail "cannot start a process to fetch blocks"
      noteChild stateDir s!"{pid} f{k}" false
      Sys.close requests
      askFetcher := askFetcher.push ask
      fetcherPid := fetcherPid.push pid
    Sys.close fetchReports
    Sys.setNonBlocking fetchDone
  -- (with --warm-programs-fork: the programs registered here, then the workers started, sharing them; before the
  -- accounts are read into the cache below, which the workers are not to share)
  if forkLate then
    let (m2, registered, line) ← warmHere world final.machine warmKeys opts.block.programCache (if recording then recordFile else "")
    -- (with --warm-code: their machine code's runs shared out among the workers, to translate as they start)
    let (aheadEntries, shares, codeLine) ← if opts.warmCode then
        warmCodeShares m2 (warmCodeFile s!"{stateDir}/{if live then "live" else "replay"}") (workerCount + 1)
      else pure ((#[] : Array WarmCode.Entry), (#[] : Array (Array Nat)), "")
    final := { final with machine := m2 }
    let (started, pids) ← startWorkers workerCount stateDir opts live (if recording then recordFile else "") askChecker hearChecker m2 aheadEntries shares
    workers := started
    workerPids := pids
    let txWorkers := if workers.size >= 2 then workers.size - 1 else workers.size
    for wi in [0:txWorkers] do
      if hw : wi < workers.size then
        workers := workers.set wi (workers[wi].warmed m2 registered) hw
    IO.println line
    if codeLine != "" then
      IO.println codeLine
  -- (with --live: the accounts the last run was using, read back into the cache before following; once the
  -- fetchers are started, as the workers are before there is much to copy, so that none of them shares the
  -- pages of what is read here)
  if live && warmMost != 0 && world.cache.on then
    let (why, file) ← Sys.readFileOrWhy (hotKeysFile livePath) (hotKeysRead warmMost)
    let keys := hotKeysOf file warmMost
    if why == 0 && keys.size != 0 then
      let (warmed, took, read, unread) ← warm world keys 32
      world := warmed
      IO.println s!"state        warmed {world.cache.count} accounts ({world.cache.bytes / 1048576} MB) of {keys.size / 32} in {took} ms: read from the store by 32 processes in {read} ms, then into the cache{if unread != 0 then s!"; {unread} whose records cannot be read now left out (a block that reads one will stop)" else ""}"
  -- (with --warm-programs: the programs the workers held at the last end registered on each before the first
  -- block, `warmPrograms`)
  if opts.warmPrograms && workers.size != 0 && !forkLate then
    let (why, file) ← Sys.readFileOrWhy (warmProgramsFile dir) 1048576
    let keys := Parallel.warmProgramKeys file
    if why == 0 && keys.size != 0 then
      let (w2, m2, pool2, line) ← warmPrograms world final.machine workers keys opts.block.mainStubs opts.block.programCache
      world := w2
      final := { final with machine := m2 }
      workers := pool2
      IO.println line
  -- ---- with --votes: the vote service is told who the validators are, of this epoch and of those after
  -- it whose stakes are known
  let sock ← if votes != 0 then Sys.udpSocket else pure 0
  let mut announced : Array UInt64 := Array.emptyWithCapacity 4
  -- (STATE/replay holds what the vote service reads and where the workers' time went: made, and checked, when
  -- either is written there, --live or not, --votes or not)
  if votes != 0 || workerCount != 0 then
    Sys.mkdir s!"{stateDir}/replay"
    let d ← Sys.openFile s!"{stateDir}/replay" 0x10000
    if Sys.isErr d then
      fail s!"cannot make {stateDir}/replay (errno {Sys.errno d})"
    else
      Sys.close d
  if live then
    let _ ← Sys.rename s!"{stateDir}/replay/children.tmp" s!"{stateDir}/replay/children"
  if votes != 0 then
    -- (the vote service counts its deadlines in slots as long as these)
    let _ ← Sys.writeFileAtomic s!"{stateDir}/replay/slot-ms.bin" (u64 (SlotTime.nsAt manifest.regimes slot / 1000000))
    -- (and how the cluster's epochs go, from the bank: the vote service counts the epochs of slots by it)
    if !(← Sys.writeFileAtomic s!"{stateDir}/replay/epochs.bin" (EpochSchedule.toBytes (scheduleOf manifest))) then
      fail s!"cannot write to {stateDir}/replay"
    for e in manifest.epochStakes do
      if e.epoch >= epochOf manifest slot then
        announce sock votes stateDir manifest e.epoch
        announced := announced.push e.epoch
  let mut announcedAt ← Sys.monoMs
  -- (programs.json says since when, and when it was updated, by the wall clock, as dates; whether a minute has gone
  -- by since it was last written is told by the clock that only moves forward: one set back would otherwise wrap
  -- `now - written` and rewrite it at every turn of the loop)
  let usageSince ← Sys.nowMs
  let mut usageWrittenAt ← Sys.monoMs
  let mut usageUnwritten := false
  let (nodeIp, nodePort) := RunBlock.parseAddr node
  -- the cluster's newest slot, as the node last said; when each slot's block was last asked for
  let mut tip : UInt64 := 0
  -- where the asking of the fetchers stands
  let mut asking := Asking.create askFetcher.size
  -- (for the `fetch` line, `Fetch`: the slot each entry of `askFirst` is for, until its block is found, and when
  -- it was first asked; what asking came to since the last line)
  let mut askSlot : Vector UInt64 4096 := Vector.replicate 4096 0
  let mut askFirst : Vector UInt64 4096 := Vector.replicate 4096 0
  let mut fetch : Fetch := {}
  let mut looked : UInt64 := 0
  -- the slot whose state is saved, and when it was
  let mut savedSlot := slot
  -- (a save going on in slices, with --save-slices: `Saving`)
  let mut saving : Option Saving := none
  let mut savedAt ← Sys.monoMs
  -- (the last `mem` lines, `memLines`: the first about a minute in)
  let mut memAt ← Sys.monoMs
  let mut memFiles : Array String := Array.emptyWithCapacity workerCount
  for wi in [0:workerCount] do
    memFiles := memFiles.push s!"{stateDir}/replay/programs-{wi}.bin"
  let mut reported ← Sys.monoMs
  let mut reportedAt : UInt64 := 0
  let mut waiting : Array Waiting := Array.emptyWithCapacity 256
  -- blocks made final; of them, those executed before they were known to be; blocks found not to be valid
  let mut n : UInt64 := 0
  let mut early : UInt64 := 0
  -- the last 1,000 blocks made final while at the tip: whether each was executed before it was final
  let mut finals : Array Bool := Array.replicate 1000 false
  let mut finalsAt : UInt64 := 0
  let mut invalid : UInt64 := 0
  let mut signers : Alpenglow.Signers := Alpenglow.signers 0 (Array.emptyWithCapacity 0)
  let mut certified : UInt64 := 0
  -- (with --stakes-cache: what an epoch's turn reads, read now, and kept as blocks are made final)
  let o := { opts.block with snapshot := snapshotCache, genesis := genesis, stakesCache := ← stakesFor opts.stakesCache world manifest }
  -- ---- leading: the key, the schedule (who leads each slot), the epoch's nodes in turbine order and
  -- where they take shreds; the next block to make, on which chain, after which set of shreds, and when
  let leadSeed ← if identityFile != "" then Sys.readFile identityFile 64 else pure (Sha256.hash "a shadow leader".toUTF8)
  if leadSeed.size != 32 then
    fail s!"{identityFile} does not hold a 32-byte key"
    return
  let leadKey := Ed25519.publicKey leadSeed
  let leading := identityFile != ""
  let shredSock ← if leading then Sys.udpSocket else pure 0
  let mut leaders := LeaderSchedule.table final.manifest 0
  let mut nodes : Array Snapshot.Voter := Array.emptyWithCapacity 0
  let mut nodesEpoch : UInt64 := 0
  let mut book : Array (ByteArray × UInt64) := Array.emptyWithCapacity 0
  let mut bookAt : UInt64 := 0
  let mut leadNext : UInt64 := 0
  let mut leadChain := final
  let mut leadRoot := ByteArray.empty
  let mut leadAt : UInt64 := 0
  let mut leadVersion : UInt64 := 0
  let mut leadReal := false
  let mut leadWindow : UInt64 := 0
  let mut made : UInt64 := 0
  -- (the last slot led, as on disk: no slot is ever led twice, which would be two blocks for it; the window
  -- the vote service last said was ready, and when that was looked for)
  -- (no record is a node that never led; one that cannot be read, or is not a slot, stops it: see `Leader.ledOf`)
  let ledFile := s!"{stateDir}/replay/led.bin"
  let mut led : UInt64 := 0
  if leading then
    let (why, ledBytes) ← Sys.readFileOrWhy ledFile 9
    let (wrong, last) := Leader.ledOf why ledBytes
    if wrong != "" then
      fail s!"{ledFile} {wrong}: not leading without the last slot led, which it could lead again"
      return
    led := last
  let mut readySeen : UInt64 := 0
  let mut readyAt : UInt64 := 0
  -- ---- with --transactions: those received for the blocks it leads, and when each came (ms)
  let opened : Option Ipc.Ring ← if transactions == "" then pure none else Ipc.Ring.openFile transactions 8192 4112
  if transactions != "" && opened.isNone then
    fail s!"cannot take transactions from {transactions}"
    return
  let intake : Ipc.Ring := match opened with
    | some r => r
    | none => noStream.intake
  let mut pool : Array ByteArray := Array.emptyWithCapacity 10000
  let mut poolAt : Array UInt64 := Array.emptyWithCapacity 10000
  -- (without --live, with --shadow: the transactions of the block led again last)
  let mut previous : Array Tx.Transaction := Array.emptyWithCapacity 0
  -- (what the last block executed worked out ahead for the block expected next: `Ahead`)
  let mut ahead := Ahead.none
  -- (where the time goes, since `since`, when `sinceN` blocks were final: `Phase`)
  let spoolFd ← if live && opts.wake then spoolWatch blocksDir else pure 0
  let mut phases ← Phase.start
  let mut since := Phase.at_ phases Phase.mark
  let mut workerFaultsAt ← faultsOf workerPids
  let mut sinceN := n
  repeat
    phases ← Phase.lap phases Phase.loop
    -- ---- a stop asked for (SIGTERM, SIGINT): between blocks, so the state saved below is that of a block
    if live then
      let sig ← Sys.stopAsked
      if sig != 0 then
        IO.println s!"stopping     {if sig == 15 then "SIGTERM" else "SIGINT"}: saving the state of slot {final.slot}, the last block final"
        break
    if intake.base != 0 then
      let now ← Sys.monoMs
      repeat
        match ← intake.pop with
        | none => break
        | some m =>
          if pool.size < 10000 then
            pool := pool.push m.data
            poolAt := poolAt.push now
      -- (a transaction's blockhash is good for about a minute: one held for two is dropped)
      if hp : 0 < poolAt.size then
        if now - poolAt[0] > 120000 then
          let mut p : Array ByteArray := Array.emptyWithCapacity 10000
          let mut pa : Array UInt64 := Array.emptyWithCapacity 10000
          for hk : k in [0:pool.size] do
            let at_ := if h : k < poolAt.size then poolAt[k] else 0
            if now - at_ <= 120000 then
              p := p.push pool[k]
              pa := pa.push at_
          pool := p
          poolAt := pa
    -- ---- a window of this node's that the vote service found ready to be built on (Agave leads from that,
    -- on its least parent, if that block was executed here)
    if leading && leadNext == 0 && (← Sys.monoMs) - readyAt >= 10 then
      readyAt ← Sys.monoMs
      let rb ← Sys.readFile s!"{stateDir}/replay/ready.bin" 48
      let s := if rb.size == 48 then Wire.u64 rb 0 else 0
      if s > readySeen && s > led && s > final.slot && LeaderSchedule.leaderAt leaders s == leadKey then
        let at_ := chainAt tree (Wire.u64 rb 8) (rb.extract 16 48)
        let parent := if h : at_ < tree.size then some tree[at_] else if final.slot == Wire.u64 rb 8 && final.id == rb.extract 16 48 then some final else none
        match parent with
        | none => pure ()  -- (not executed yet: looked for again)
        | some c =>
          let file ← Sys.readFile s!"{blocksDir}/{c.slot}.block" 0x8000000
          readySeen := s
          if file.size >= 104 + Shred.dataPayload then
            leadNext := s
            leadChain := c
            leadRoot := Block.rootOf (file.extract (file.size - Shred.dataPayload) file.size)
            leadAt := 0
            leadReal := true
      if s > readySeen && s + 4 <= final.slot then
        readySeen := s
    -- ---- a block to make as the slot's leader (or as if this node were)
    if leadNext != 0 && (← Sys.monoMs) >= leadAt && (!leadReal || leadNext > led) then
      phases ← Phase.lap phases Phase.loop
      let started ← Sys.monoMs
      let target := leadNext
      leadNext := 0
      let epoch := epochOf final.manifest target
      if nodes.size == 0 || nodesEpoch != epoch then
        nodes := Turbine.nodes (stakesOf final.manifest epoch).voters
        nodesEpoch := epoch
      if started - bookAt >= 60000 || book.size == 0 then
        book ← shredBook nodeIp nodePort
        bookAt := started
      -- (the chain built on as it is now, not as it was noted: a block may have been made final since,
      -- `Chain.asNow`)
      leadChain := leadChain.asNow tree final
      -- (transactions only once the status cache holds the last 151 blocks: before, one already processed
      -- would not be known as such)
      let ready := leadChain.processed.size >= 151
      let offered := if ready then pool else Array.emptyWithCapacity 0
      let me := positionOf nodes leadKey
      -- (as the leader, the block goes out as it is made, and takes what comes until its slot's time is up: a
      -- window's slots each end a slot's time after the one before, from when its first began, less 56 ms for the
      -- end of the block to go out)
      if target % 4 == 0 then
        leadWindow := started
      let start := Stream.start leadSeed leadKey target leadChain.slot leadVersion offered (if ready then poolAt else Array.emptyWithCapacity 0)
      let stream := if !leadReal then start
        else { start with
          live := true, sock := shredSock, nodes := nodes, me := me, book := book,
          next := addressOf book (LeaderSchedule.leaderAt leaders (target + 4)), intake := (if ready then intake else noStream.intake),
          deadline := if passing then started + 100
            else leadWindow + SlotTime.span final.manifest.regimes (target - target % 4) target / 1000000 - 56 }
      passing := false
      -- (the footer rewards those who voted eight slots before, as the vote service finds them by the end of
      -- the slot; in shadow, waited for 100 ms at most)
      signers := signersFor final.manifest signers (target - 8)
      let rewarded := { stream with
        rewards := (if votes != 0 then s!"{stateDir}/replay/rewards.bin" else ""), signers := signers,
        deadline := (if leadReal then stream.deadline else started + 100) }
      if leadReal then
        -- (on disk before the first shred goes)
        led := target
        if !(← Sys.writeFileDurable ledFile s!"{stateDir}/replay" (u64 target)) then
          fail s!"cannot write {ledFile}: not leading without it"
          return
      let leadFrom ← if timing then Sys.nowUs else pure 0
      let (w, r) ← lead world leadChain o rewarded leadRoot 0 ByteArray.empty
      let leadTo ← if timing then Sys.nowUs else pure 0
      let data := r.stream.data
      let check := Block.verify data leadKey 0 leadChain.latest leadRoot
      let ok := r.error == "" && check.error == ""
      let took := (← Sys.monoMs) - started
      if timing then
        IO.println s!"timing: slot {target}: led from {leadFrom} to {leadTo}, checked by {← Sys.nowUs}; window began {(leadWindow - 0x100000000) * 1000}, deadline {(rewarded.deadline - 0x100000000) * 1000}, {if leadReal then "real" else "shadow"}"
      if leadReal && ok then
        -- kept like a block received: saved, held as executed, built on, and told of
        let _ ← Sys.writeFileMode s!"{blocksDir}/{target}.block" (RunBlock.pack { Block.failed "" with leader := leadKey } leadChain.latest leadRoot data) 0x1a4
        waiting := waiting.push w
        tree := tree.push r.chain
        tell sock votes (executedEvent w true)
        made := made + 1
        IO.println s!"slot {target}: led, block {Base58.encode w.id} on slot {leadChain.slot}, {r.kept.size} of {r.stream.offered.size} transactions, {rewarding w.final}, {r.stream.count} shreds, bank hash {Base58.encode r.chain.bankHash} · {took} ms"
        -- (the pool: what was offered and did not go in)
        if ready then
          let mut p : Array ByteArray := Array.emptyWithCapacity 10000
          let mut pa : Array UInt64 := Array.emptyWithCapacity 10000
          let mut j := 0
          for hk : k in [0:r.stream.offered.size] do
            if hj : j < r.kept.size then
              if r.kept[j] == k then
                j := j + 1
                continue
            p := p.push r.stream.offered[k]
            pa := pa.push (if h : k < r.stream.times.size then r.stream.times[k] else 0)
          pool := p
          poolAt := pa
        if (target + 1) % 4 != 0 then
          -- (with --pass-over-third, after the second slot of a window, the fourth: made at once, on the second)
          passing := opts.passOverThird && target % 4 == 1
          leadNext := if passing then target + 2 else target + 1
          leadChain := r.chain
          leadRoot := if hd : 0 < data.size then Block.rootOf data[data.size - 1] else ByteArray.empty
          leadAt := 0
      else if leadReal then
        IO.println s!"slot {target}: as its leader, made and sent a block that is not valid: {if r.error != "" then r.error else check.error}"
      else
        let order := Turbine.tree nodes me (Turbine.rng leadKey target true 0 true) 1
        let root := if hr : 0 < order.size then (if hn : order[0] < nodes.size then nodes[order[0]].vote else ByteArray.empty) else ByteArray.empty
        let addr := addressOf book root
        IO.println s!"slot {target}: as its leader this node would make block {Base58.encode w.id} on slot {leadChain.slot}: {r.kept.size} of {offered.size} transactions, {rewarding w.final}, {r.stream.count} shreds, bank hash {Base58.encode r.chain.bankHash}, {if ok then "valid" else s!"NOT VALID ({if r.error != "" then r.error else check.error})"}, in {took} ms; its first shred to {Base58.encode root} at {if addr == 0 then "no known address" else s!"{Ip.toString (addr >>> 16).toUInt32}:{addr &&& 0xFFFF}"}"
      phases ← Phase.lap phases Phase.lead
    if (count != 0 && n == count) || (opts.until_ != 0 && final.slot >= opts.until_) then
      break
    -- (the vote service is told again every ten seconds, in case it started since)
    if votes != 0 && (← Sys.monoMs) - announcedAt >= 10000 then
      announcedAt ← Sys.monoMs
      for e in announced do
        if e >= epochOf final.manifest final.slot then
          tell sock votes (signersEvent e)
    -- (where the workers' time went, by program, each minute: the node serves it at /programs.json)
    if workerCount != 0 && (← Sys.monoMs) - usageWrittenAt >= 60000 then
      usageWrittenAt ← Sys.monoMs
      let updated ← Sys.nowMs
      let mut files : Array String := Array.emptyWithCapacity workerCount
      for wi in [0:workerCount] do
        files := files.push s!"{stateDir}/replay/programs-{wi}.bin"
      if !(← Sys.writeFileAtomic s!"{stateDir}/replay/programs.json" (← Parallel.usageJson files usageSince updated 300).toUTF8) && !usageUnwritten then
        usageUnwritten := true
        IO.eprintln s!"leansol replay: cannot write {stateDir}/replay/programs.json: the workers' time by program is not reported"
    -- ---- the next final block
    let mut chosen := Sbpf.notFound
    if live then
      -- what has arrived in the directory since
      phases ← Phase.lap phases Phase.loop
      for s in [1:257] do
        let sl := final.slot + s.toUInt64
        if waitingAt waiting sl == Sbpf.notFound then
          let w ← savedBlock blocksDir sl
          if w.block.error == "" then
            waiting := waiting.push w
            if timing then
              IO.println s!"timing: slot {sl}: found {← Sys.nowUs}"
            -- (found: when it was asked for, if it was, for the `fetch` line)
            let wasAsked := askSlot[sl.toNat % 4096]'(by omega) == sl
            let first := askFirst[sl.toNat % 4096]'(by omega)
            let at_ ← Sys.monoMs
            fetch := fetch.found wasAsked (if at_ >= first then at_ - first else 0)
            if wasAsked then
              askSlot := askSlot.set (sl.toNat % 4096) 0 (by omega)
      phases ← Phase.lap phases Phase.blocks
      -- (with --certs-aside: the certificates of the blocks held asked about ahead, those of the lowest slots first)
      prover ← askCertsAhead prover waiting final.manifest
      -- (with --certs-aside: the answers that came about certificates, each for the block it is about:
      -- `takeCertAnswers`)
      if prover.on then
        let (p, ws, s, proven, taken) ← takeCertAnswers prover waiting signers final.manifest opts.checkCerts stopFile
        prover := p
        waiting := ws
        signers := s
        certified := certified + proven
        certsByProcess := certsByProcess + taken
      let (found, _, _, known) := next waiting final.slot final.id true
      if found == Sbpf.notFound && waitingAt waiting known != Sbpf.notFound then
        -- (the block held for that slot is not the one the chain made final: it goes, to be fetched again)
        IO.println s!"slot {known}: the block held is not the one the chain made final (their ids differ), and is fetched again"
        Sys.unlink s!"{blocksDir}/{known}.block"
        let mut kept : Array Waiting := Array.emptyWithCapacity waiting.size
        for w in waiting do
          if w.slot != known then
            kept := kept.push w
        waiting := kept
        continue
      chosen := found
      let mut missing := known
      if chosen == Sbpf.notFound then
        -- no footer already checked leads on: the latest that would is checked (or else the latest that wants
        -- another block than one held), and dropped if it does not hold
        let (unproven, leads, against, more) := next waiting final.slot final.id false
        if missing == 0 then
          missing := more
        let via := if leads < waiting.size then leads else against
        if hv : via < waiting.size then
          let w := waiting[via]'hv
          -- (checked here, or with --certs-aside by the process that checks them: asked, and blocks are executed
          -- ahead meanwhile, its answer taken above when it comes; the same check, `Alpenglow.finalProven` with the
          -- same validators, either way. Here after all if it cannot be sent, or the process ended or is stuck)
          let mut verdict : Option Bool := none
          let mut here := !prover.on
          if prover.on then
            let (p1, epoch, voters, d) := certValidators prover final.manifest w.final.finalSlot
            let (asked, why) ← p1.settle w.slot w.id w.version epoch d voters w.block.certificates Prover.patience
            prover := asked
            if why != "" then
              IO.println s!"slot {w.slot}: {why}"
              here := true
          if here then
            signers := signersFor final.manifest signers w.final.finalSlot
            verdict := some (Alpenglow.finalProven w.final signers w.version)
            certsHere := certsHere + 1
          match verdict with
          | none => pure ()
          | some holds =>
            if holds then
              waiting := waiting.set via { w with proven := true } hv
              chosen := unproven
              certified := certified + 1
            else
              IO.println s!"slot {w.slot}: its certificate that slot {w.final.finalSlot} is final does not hold, and is ignored"
              waiting := waiting.set via { w with final := Alpenglow.parse ByteArray.empty } hv
              continue
      phases ← Phase.lap phases Phase.certs
      -- blocks that are not here are asked for: those the chain is known to need, and those old enough
      -- that the node should have delivered them by now
      let now ← Sys.monoMs
      if now - looked >= 500 then
        looked := now
        tip := tipAfter tip (← RunBlock.httpGet nodeIp nodePort "/summary.json")
        -- a fetcher that has ended reports nothing more, and is written to only when it has room: without
        -- this, the slots in its hand would hold its room for ever (twice a second: one wait4 a fetcher)
        for hk : k in [0:fetcherPid.size] do
          if !asking.isGone k then
            let why ← Parallel.ended fetcherPid[k]
            if why != "" then
              asking := asking.ended k
              IO.println s!"fetch        fetcher {k} {why}: the others take its slots ({asking.left} of {fetcherPid.size} left)"
        if fetcherPid.size != 0 && asking.left == 0 then
          fail s!"every one of the {fetcherPid.size} fetchers has ended: no missing block can be fetched"
      if askFetcher.size != 0 then
        asking ← asking.collect fetchDone now
        let (asked, slots, firsts, counted) ← askFetchers asking askFetcher (wantedSlots waiting final.slot missing tip) missing now askSlot askFirst fetch
        asking := asked
        askSlot := slots
        askFirst := firsts
        fetch := counted
      phases ← Phase.lap phases Phase.ask
    else
      -- of the blocks saved for the slots after this one: the one built on it that leads to a block some
      -- footer calls final (a leader's blocks can be passed over by the next leader), or, where the saved
      -- blocks end and no footer says, the first one built on it
      phases ← Phase.lap phases Phase.loop
      for s in [1:65] do
        if waitingAt waiting (final.slot + s.toUInt64) == Sbpf.notFound then
          let w ← savedBlock blocksDir (final.slot + s.toUInt64)
          if w.block.error == "" then
            waiting := waiting.push w
      phases ← Phase.lap phases Phase.blocks
      -- (the certificates of the blocks saved asked about ahead, those of the lowest slots first; the answers about
      -- blocks of slots made final, passed over, dropped)
      if checkSignatures then
        prover := prover.prune final.slot
        prover ← askCertsAhead prover waiting final.manifest
      if hw : waiting.size = 0 then
        fail s!"no block is saved for the slots after {final.slot}"
        return
      else
        let (found, _, _, _) := next waiting final.slot final.id false
        chosen := found
        let mut first := waiting[0]'(by omega)
        for hk : k in [0:waiting.size] do
          let w := waiting[k]'hk.upper
          if w.slot < first.slot then
            first := w
          if found == Sbpf.notFound && w.parent == final.slot && (if hc : chosen < waiting.size then w.slot < (waiting[chosen]'hc).slot else true) then
            chosen := k
        if hc : chosen < waiting.size then
          -- (a block whose certificate does not hold is no block; checked with the signatures)
          let w := waiting[chosen]'hc
          if checkSignatures && w.final.finalSlot != 0 then
            -- (by the process that checks certificates, asked ahead, or here: `offlineCert`)
            let (p, s, holds, byProcess, differs) ← offlineCert prover signers final.manifest w opts.checkCerts
            prover := p
            signers := s
            if byProcess then
              certsByProcess := certsByProcess + 1
            else
              certsHere := certsHere + 1
            if differs != "" then
              stopAt stopFile w.slot differs
            if !holds then
              stopAt stopFile w.slot s!"slot {w.slot}: its certificate that slot {w.final.finalSlot} is final does not hold"
        else
          fail s!"the block saved for slot {first.slot} is built on slot {first.parent}, and the state is that of slot {final.slot}"
          return
      phases ← Phase.lap phases Phase.certs
    if hc : chosen < waiting.size then
      -- its chain: the one it was executed into ahead of now, or executed now
      let w := waiting[chosen]'hc
      let at_ := chainAt tree w.slot w.id
      let mut c := final
      if tip != 0 && tip <= w.slot + 32 then
        let place := (finalsAt % 1000).toNat
        if hr : place < finals.size then
          finals := finals.set place (at_ < tree.size) hr
        finalsAt := finalsAt + 1
      if ht : at_ < tree.size then
        c := tree[at_]
        early := early + 1
      else if w.executed then
        stopAt stopFile w.slot s!"slot {w.slot}: the chain made final a block whose bank hash differs from the one worked out here. The state saved is that of slot {savedSlot}, and the blocks since are in {blocksDir}"
      else
        -- (without --live, --shadow N: every Nth block is made again from its own transactions, at its own time,
        -- as this node would lead it, offered with the previous block's again: none of those may go in, and the
        -- block made, executed as a validator would execute it, must give the bank hash in its footer. With
        -- --transactions, half its own come to the intake just before, to be taken while the block is made.)
        -- (and the reward certificates the block's own leader made must hold here)
        let rewarded ← if live || shadow == 0 || n % shadow != 0 || w.final.rewardSlot == 0 then pure "" else do
          signers := signersFor final.manifest signers w.final.rewardSlot
          pure s!"; its leader's {w.final.rewardBits.size} reward certificates of slot {w.final.rewardSlot} {if Alpenglow.rewardsProven w.final signers w.version then "hold" else "DO NOT HOLD"}"
        let tried : Option (Executed × String × Executed × UInt64) ← if live || shadow == 0 || n % shadow != 0 then pure none else do
          let mut offered : Array ByteArray := Array.emptyWithCapacity (2 * w.block.transactions.size)
          let half := if intake.base != 0 then w.block.transactions.size / 2 else w.block.transactions.size
          for hk : k in [0:w.block.transactions.size] do
            if k < half then
              offered := offered.push w.block.transactions[k].serialize
            else
              let _ ← intake.push 0 w.block.transactions[k].serialize
          let mut earlier := Set64.create 8192
          for tx in previous do
            offered := offered.push tx.serialize
            earlier := earlier.insert (Leader.key tx)
          let start := Stream.start leadSeed leadKey w.slot final.slot w.version offered (Array.emptyWithCapacity 0)
          let (lw, lr) ← lead world final o { start with intake := intake, deadline := (← Sys.monoMs) + 200 }
            (Sbpf.zeros ByteArray.empty 32) w.block.producedAt w.block.certificates
          let mut again_ : UInt64 := 0
          for tx in lw.block.transactions do
            if earlier.contains (Leader.key tx) then
              again_ := again_ + 1
          let replayed ← step world final { lw with block := { lw.block with bankHash := ByteArray.empty } } { o with live := true }
            false (Array.emptyWithCapacity 0) (Array.emptyWithCapacity 0) noStream (Array.emptyWithCapacity 0) Ahead.none none false
          pure (some (lr, (Block.verify lr.stream.data leadKey 0 final.latest (Sbpf.zeros ByteArray.empty 32)).error, replayed, again_))
        phases ← Phase.lap phases Phase.lead
        checksAsked ← askChecks askChecker checksAsked w (nextOn waiting w)
        let stepFrom ← if timing && live then Sys.nowUs else pure 0
        let r ← step world final w o (n == 0) askChecker hearChecker noStream workers ahead (nextOn waiting w) false
        let stepTo ← if timing && live then Sys.nowUs else pure 0
        phases ← Phase.ofStep phases r.phases
        workers := r.workers
        ahead := r.ahead
        match tried with
        | none => pure ()
        | some lc =>
          let lr := lc.1
          let replayed := lc.2.2.1
          let again_ := lc.2.2.2
          previous := w.block.transactions
          let same := lr.chain.bankHash == replayed.chain.bankHash && replayed.kept.size == lr.kept.size
          IO.println s!"slot {w.slot}: led again from its {w.block.transactions.size} transactions and the previous block's, most fee first: {lr.kept.size.toUInt64 - again_} of its own went in, {again_} of the others{if again_ == 0 then "" else " (ALREADY PROCESSED)"}, in {lr.stream.count} shreds; executed as made, {if same then "the bank hash it states" else "A DIFFERENT BANK HASH"}; {if lr.error != "" then lr.error else if lc.2.1 != "" then lc.2.1 else "the block is valid"}{rewarded}"
        signaturesBad := signaturesBad + r.bad
        if checkSignatures then
          signaturesChecked := signaturesChecked + r.signatures
        if r.error != "" then
          stopAt stopFile w.slot s!"slot {w.slot}: {r.error}"
        tell sock votes (executedEvent w (r.chain.bankHash == w.block.bankHash))
        if timing && live then
          IO.println s!"timing: slot {w.slot}: executed from {stepFrom} to {stepTo}, told {← Sys.nowUs}, final already, {w.block.transactions.size} transactions"
        if live && r.chain.bankHash != w.block.bankHash then
          stopAt stopFile w.slot s!"slot {w.slot}: its bank hash differs from the one its footer states, on slot {final.slot}. The state saved is that of slot {savedSlot}, and the blocks since are in {blocksDir}"
        -- (with --follow, offline only, the chain goes on from the bank hash the block's footer states: what was
        -- worked out here stays what the block is checked against, above, and is never replaced by it)
        c := if o.follow && !live && w.block.bankHash.size == 32 then { r.chain with bankHash := w.block.bankHash } else r.chain
      -- it is final: what it changed joins the final world, and of the chains executed ahead only those
      -- built on it stay
      let turned := c.manifest.epochStakes.size != final.manifest.epochStakes.size
      -- (and whether it paid the last of an epoch's stake rewards: then, as at a turn, memory is given back below)
      let paidOut := final.owingFrom.size != 0 && c.owingFrom.size == 0
      -- (a save going on in slices first has its copy of what is held done: `Saving.beforeSettle`)
      let (sv1, w1) ← Saving.beforeSettleOf saving world
      saving := sv1
      world := w1
      if h : 0 < c.layers.size then
        world := world.settle c.layers[0]
        settleStakes o.stakesCache c.slot c.layers[0]
      let kept := descendants tree c
      for d in tree do
        if !(d.slot == c.slot && d.id == c.id) && chainAt kept d.slot d.id == Sbpf.notFound then
          IO.println s!"slot {d.slot}: executed, but not on the chain made final: dropped"
      tree := kept
      final := { c with layers := Array.emptyWithCapacity 0 }
      n := n + 1
      tell sock votes (finalEvent final)
      let mut later : Array Waiting := Array.emptyWithCapacity 256
      for x in waiting do
        if x.slot > final.slot then
          later := later.push x
      waiting := later
      -- an epoch's turn leaves what it worked out in files, for a run that goes on from a state saved after it:
      -- the stakes of the epoch after, and the stake rewards being paid
      let stakes := final.manifest.epochStakes
      -- (the stake accounts transactions changed since the snapshot, each once from here: one is listed again by
      -- each transaction that changes it, which an epoch's blocks do many times over, and stake-keys.bin with them.
      -- The same addresses, each where it first was, so the list a turn works from, `Epoch.distinct` of all of
      -- them, is as it was)
      if turned then
        world := { world with stakeKeys := Epoch.distinct world.stakeKeys }
      if h : turned ∧ 0 < stakes.size then
        let nextStakes := stakes[stakes.size - 1]'(by omega)
        -- (with the payout they are of, as the EpochRewards sysvar records it, for a run that goes on from a
        -- state saved during it to check)
        let record := (← world.get Sbpf.epochRewardsSysvar).data
        let rewardsFile := Resume.rewardsFile record final.owingFrom final.owing
        -- (on the disk before any bank.bin that counts on them is)
        if !(← Sys.writeFileDurable s!"{dir}/stakes-{nextStakes.epoch}.bin" dir (Snapshot.EpochStakes.toBytes nextStakes)) || !(← Sys.writeFileDurable s!"{dir}/rewards.bin" dir rewardsFile) then
          fail s!"cannot write to {dir}"
        if votes != 0 then
          announce sock votes stateDir final.manifest nextStakes.epoch
          announced := announced.push nextStakes.epoch
      phases ← Phase.lap phases Phase.settle
      -- ---- with enough held, or after ten minutes, the changes go to the log (and with --save-every N, every N blocks)
      let now ← Sys.monoMs
      let checkpointDue := (live && (world.full || now - savedAt > 600000)) || (opts.saveEvery != 0 && n % opts.saveEvery == 0)
      -- (for `giveBackIf` below: whether a save is done here, all at once; one in slices gives back as it ends there, in
      -- `Saving.sliceOf`)
      let savedNow := (checkpointDue || world.full) && opts.saveSlices == 0
      -- (a save still going on in slices is done first: each save is where it would be done at once)
      if checkpointDue || world.full then
        let (sv1, w1, saved1) ← Saving.sliceOf saving world 0 savedSlot opts.giveBack (live || timing)
        saving := sv1
        world := w1
        savedSlot := saved1
      -- (offline, the state goes to STATE/replay, and the blocks stay)
      let blocksOf := if live then blocksDir else ""
      if checkpointDue then
        let held := world.held.accounts.size
        if opts.saveSlices != 0 then
          match ← Saving.ofChain world dir blocksOf opts.keepBlocks savedSlot final with
          | some (sv, w2) =>
            world := w2
            saving := some sv
          | none => fail s!"cannot save the state in {dir}"
        else
          world ← checkpoint world dir blocksOf opts.keepBlocks savedSlot final
          savedSlot := final.slot
          IO.println s!"state        saved at slot {final.slot}: {held} accounts were held, the log is {Fmt.thousands world.logged} bytes · {(← Sys.monoMs) - now} ms"
        savedAt := now
      else if world.full then
        if opts.saveSlices != 0 then
          match ← Saving.begin world final.slot false dir "" "" savedSlot ByteArray.empty (Array.emptyWithCapacity 0) ByteArray.empty ByteArray.empty with
          | some (sv, w2) =>
            world := w2
            saving := some sv
          | none => world ← world.save final.slot
        else
          let held := world.held.accounts.size
          world ← world.save final.slot
          if timing then
            IO.println s!"state        held accounts written to the log at slot {final.slot}: {held} accounts were held, the log is {Fmt.thousands world.logged} bytes · {(← Sys.monoMs) - now} ms"
      -- (and a slice of the save going on)
      let (sv1, w1, saved1) ← Saving.sliceOf saving world opts.saveSlices savedSlot opts.giveBack (live || timing)
      saving := sv1
      world := w1
      savedSlot := saved1
      -- ---- once a save is done (here, or in `Saving.sliceOf`), and after an epoch's turn and the last block of its payout, the memory of the free
      -- blocks of the allocator's larger classes past a reserve goes back to the system (`Alloc.giveBack`, `--give-back`):
      -- what was held until the save, or worked out for the turn and the payout, was let go of, but the allocator
      -- keeps every block let go of for the next request of its class, so that the process would hold for good the
      -- most each class ever had in use at once. Here, between blocks, what it takes (and the page faults of the
      -- blocks next used) comes once, and in the save's time
      giveBackIf (savedNow || turned || paidOut) opts.giveBack (live || timing)
      phases ← Phase.lap phases Phase.save
      if live && now - reported >= 5000 then
        let wf ← faultsOf workerPids
        let workerFaults := if wf >= workerFaultsAt then wf - workerFaultsAt else 0
        workerFaultsAt := wf
        let (fetchNow, kept) := Fetch.sample askSlot askFirst final.slot now askFetcher.size.toUInt64 asking.busy waiting
        askSlot := kept
        let _ ← Sys.writeFileAtomic s!"{blocksDir}/replay.json" (← status final.slot n early certified tip savedSlot false finals finalsAt (Phase.json phases (Phase.at_ phases Phase.mark - since) (n - sinceN) workerFaults) (fetch.json fetchNow))
        IO.println s!"slot {final.slot}: {n} blocks executed, every bank hash matching, {early} of them before they were final, {certified} certificates checked{if invalid != 0 then s!", {invalid} blocks not valid" else ""} · {(now - reported) / (n - reportedAt)} ms a block · {if tip > final.slot then tip - final.slot else 0} slots behind"
        IO.println (Phase.line phases (Phase.at_ phases Phase.mark - since) (n - sinceN) workerFaults)
        IO.println (fetch.line fetchNow)
        if workers.size != 0 then
          IO.println (Phase.workersLine phases)
        if now - memAt >= memEvery then
          memAt := now
          memLines world final waiting tree memFiles
        fetch := {}
        reported := now
        reportedAt := n
        since := Phase.at_ phases Phase.mark
        phases := Phase.restart phases
        sinceN := n
      else if !live && timing && Phase.at_ phases Phase.mark - since >= 5000000 then
        let wf ← faultsOf workerPids
        IO.println (Phase.line phases (Phase.at_ phases Phase.mark - since) (n - sinceN) (if wf >= workerFaultsAt then wf - workerFaultsAt else 0))
        if workers.size != 0 then
          IO.println (Phase.workersLine phases)
        if now - memAt >= memEvery then
          memAt := now
          memLines world final waiting tree memFiles
        workerFaultsAt := wf
        since := Phase.at_ phases Phase.mark
        phases := Phase.restart phases
        sinceN := n
      continue
    -- ---- with --live, none can be made final yet: the first block that can be executed is, on its parent's
    -- chain, ahead of being known final (if its bank hash is not the one its footer states, nothing is built on it)
    let mut best := Sbpf.notFound
    for hk : k in [0:waiting.size] do
      let x := waiting[k]'hk.upper
      if !x.executed && (if hb : best < waiting.size then x.slot < (waiting[best]'hb).slot else true) then
        let p := chainAt tree x.parent x.block.parentId
        if (x.parent == final.slot && (final.id.size == 0 || x.block.parentId == final.id))
            || (if hp : p < tree.size then (tree[p]'hp).layers.size < aheadMost else false) then
          best := k
    if hb : best < waiting.size then
      let x := waiting[best]'hb
      waiting := waiting.set best { x with executed := true } hb
      let p := chainAt tree x.parent x.block.parentId
      phases ← Phase.lap phases Phase.certs
      checksAsked ← askChecks askChecker checksAsked x (nextOn waiting x)
      let stepFrom ← if timing then Sys.nowUs else pure 0
      let r ← step world (if hp : p < tree.size then tree[p]'hp else final) x o false askChecker hearChecker noStream workers ahead
        (nextOn waiting x) true
      let stepTo ← if timing then Sys.nowUs else pure 0
      phases ← Phase.ofStep phases r.phases
      workers := r.workers
      ahead := r.ahead
      let valid := r.error == "" && r.chain.bankHash == x.block.bankHash
      tell sock votes (executedEvent x valid)
      if timing then
        IO.println s!"timing: slot {x.slot}: executed from {stepFrom} to {stepTo}, told {← Sys.nowUs}, ahead, {x.block.transactions.size} transactions"
      if valid then
        tree := tree.push r.chain
        leadVersion := x.version
        -- the block that ends a window: the next window's leader builds on it
        if (x.slot + 1) % 4 == 0 then
          let s := x.slot + 1
          if LeaderSchedule.leaderAt leaders s == ByteArray.empty then
            leaders := LeaderSchedule.table final.manifest 0
          -- (the vote service is told two windows ahead, to have the footers' reward certificates ready)
          if (leading && LeaderSchedule.leaderAt leaders (s + 8) == leadKey) || (shadow != 0 && ((s + 8) / 4) % shadow == 0) then
            tell sock votes (leadEvent (s + 8))
          if shadow != 0 && (s / 4) % shadow == 0 && leadNext == 0 then
            let file ← Sys.readFile s!"{blocksDir}/{x.slot}.block" 0x8000000
            if file.size >= 104 + Shred.dataPayload then
              tell sock votes (leadEvent s)
              leadNext := s
              leadChain := r.chain
              leadRoot := Block.rootOf (file.extract (file.size - Shred.dataPayload) file.size)
              leadAt := 0
              leadVersion := x.version
              leadReal := false
      else
        invalid := invalid + 1
        IO.println s!"slot {x.slot}: {if r.error != "" then r.error else "its bank hash is not the one its footer states"}, so it is not built on"
      continue
    phases ← Phase.lap phases Phase.loop
    -- (with --live, while no block is made final, where the time goes and what asking comes to are still said
    -- every 5 s, as when blocks are: a stall shows in them)
    if live then
      let now ← Sys.monoMs
      if now - reported >= 5000 then
        let wf ← faultsOf workerPids
        let workerFaults := if wf >= workerFaultsAt then wf - workerFaultsAt else 0
        workerFaultsAt := wf
        let (fetchNow, kept) := Fetch.sample askSlot askFirst final.slot now askFetcher.size.toUInt64 asking.busy waiting
        askSlot := kept
        let _ ← Sys.writeFileAtomic s!"{blocksDir}/replay.json" (← status final.slot n early certified tip savedSlot false finals finalsAt (Phase.json phases (Phase.at_ phases Phase.mark - since) (n - sinceN) workerFaults) (fetch.json fetchNow))
        IO.println s!"slot {final.slot}: {n - reportedAt} blocks made final in the last {(now - reported) / 1000} s, none now · {if tip > final.slot then tip - final.slot else 0} slots behind"
        IO.println (Phase.line phases (Phase.at_ phases Phase.mark - since) (n - sinceN) workerFaults)
        IO.println (fetch.line fetchNow)
        if workers.size != 0 then
          IO.println (Phase.workersLine phases)
        if now - memAt >= memEvery then
          memAt := now
          memLines world final waiting tree memFiles
        fetch := {}
        reported := now
        reportedAt := n
        since := Phase.at_ phases Phase.mark
        phases := Phase.restart phases
        sinceN := n
      phases ← Phase.lap phases Phase.loop
    -- (or until the answer about a certificate comes, if one was asked for)
    -- (a save going on in slices takes the time there is: a slice, and no sleep; so does the log's index doubling)
    if saving.isSome || world.indexGrowing then
      let (sv1, w1, saved1) ← Saving.sliceOf saving world opts.saveSlices savedSlot opts.giveBack (live || timing)
      saving := sv1
      world := w1
      savedSlot := saved1
      phases ← Phase.lap phases Phase.save
      prover ← prover.wait 0
    else if spoolFd != 0 && !(prover.on && prover.out) then
      spoolWait spoolFd 20
    else
      prover ← prover.wait 20
    phases ← Phase.lap phases Phase.sleep
  -- (a save going on in slices is finished before the last one, or the end)
  let (_, w1, saved1) ← Saving.sliceOf saving world 0 savedSlot giveBackOff false
  world := w1
  savedSlot := saved1
  if live || timing then
    phases ← Phase.lap phases Phase.loop
    let wf ← faultsOf workerPids
    IO.println (Phase.line phases (Phase.at_ phases Phase.mark - since) (n - sinceN) (if wf >= workerFaultsAt then wf - workerFaultsAt else 0))
    if live then
      IO.println (fetch.line (Fetch.sample askSlot askFirst final.slot (← Sys.monoMs) askFetcher.size.toUInt64 asking.busy waiting).1)
    if workers.size != 0 then
      IO.println (Phase.workersLine phases)
    memLines world final waiting tree memFiles
  -- (with --warm-programs: the programs the workers hold, for the next start: `warmPrograms`)
  if opts.warmPrograms && workers.size != 0 then
    let held := Parallel.warmProgramsOf workers
    let _ ← Sys.writeFileAtomic (warmProgramsFile dir) held
    -- (with --warm-code: the runs of their machine code translated, for the next start: `warmCodeShares`)
    if opts.warmCode && opts.sharedCode then
      let code ← warmCodeOf world final.machine (Parallel.warmProgramKeys held) (if recording then recordFile else "")
      let _ ← Sys.writeFileAtomic (warmCodeFile dir) code
  if live then
    let saved ← checkpoint world dir blocksDir opts.keepBlocks savedSlot final
    -- (and the accounts in use, for the next start: `warm`)
    if warmMost != 0 && saved.cache.on then
      let hot := hotKeys saved warmMost
      if hot.size > 16 then
        let _ ← Sys.writeFileDurable (hotKeysFile dir) dir hot
    IO.println s!"state        saved at slot {final.slot}, bank hash {Base58.encode final.bankHash}"
  for fd in askChecker do
    Sys.close fd
  if checkSignatures then
    IO.println s!"signatures   {Fmt.thousands signaturesChecked} checked in {checkers} processes, {signaturesBad} did not verify"
  if certsByProcess + certsHere != 0 then
    IO.println s!"certificates {Fmt.thousands certsByProcess} checked by the process that checks them{if opts.checkCerts then " (and here too, the same)" else ""}, {Fmt.thousands certsHere} here"

/-- The replay command. -/
def main : IO Unit := do
  match ← parseOptions (← RunProgram.args) with
  | none => pure ()
  | some opts => run opts

end RunReplay
