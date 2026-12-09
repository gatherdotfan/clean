import Solana.Accounts
import RunReplay

/-! The processes that read ahead of an epoch's turn (`RunReplay.readAhead`) change nothing it works out.

`turn` reads every stake account, one after another; with thousands of them, `readers` processes first read
them too, each a share, so that the store's pages are in memory when `turn` reaches them. They read with
`World.peek`, which must find every account where `World.get` does: as held in memory, as a log of changes has
it, or as the snapshot's store does. And they must all be gone once `turn` is through.

Here 6,000 stake accounts, delegated to 40 validators, lie in the snapshot's store; every seventh has a newer
version in an older log of changes and every seventeenth one in a newer log, every eleventh one is held as final
blocks left it, every thirteenth as a block not yet final left it, and every nineteenth as the block being
executed leaves it. The turn's result is printed as a hash of all it returns: the same as main's `turn` gives on
this input, before the readers were added. Also: a record that cannot be read is absent to `peek` (and stops
nothing); fewer than 4,096 stake accounts start no reader; a turn that cannot start any (no process may be
made) works out the same; and no reader outlives the turn, the first or those it started (this process
takes them in as they are orphaned: `PR_SET_CHILD_SUBREAPER`). (Runs as machine code only: it uses files and
processes.)
-/

open RunReplay

def base : String := "build/tests/turn-read-ahead"

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

/-- A validator's vote account data (3,762 bytes, today's layout, with a BLS key), its credits ending at `epoch`. -/
def voteData (vote node : ByteArray) (seed : Nat) (slot epoch : UInt64) : ByteArray := Id.run do
  let mut b := Wire.putU32 (ByteArray.emptyWithCapacity 3762) 3
  b := ((b ++ node) ++ node) ++ vote ++ vote
  b := Wire.putU64 (Wire.putU16 (Wire.putU16 b 500) 10000) 0
  b := (b.push 1 ++ Sha256.hash vote) ++ (Sha256.hash node).extract 0 16
  b := Wire.putU64 b 31
  for k in [0:31] do
    b := Wire.putU32 (Wire.putU64 (b.push 0) (slot - 30 + k.toUInt64)) (31 - k).toUInt64
  b := Wire.putU64 (b.push 1) (slot - 40)
  b := Wire.putU64 (Wire.putU64 b 1) epoch ++ node
  let n : UInt64 := epoch + 1
  b := Wire.putU64 b n
  let mut total : UInt64 := 0
  for k in [0:n.toNat] do
    let before := total
    total := total + 400000 + ((k * 7919 + seed * 104729) % 30000).toUInt64
    b := Wire.putU64 (Wire.putU64 (Wire.putU64 b (epoch + 1 - n + k.toUInt64)) total) before
  b := Wire.putU64 (Wire.putU64 b slot) 1764800000
  while b.size < 3762 do
    b := b.push 0
  return b

/-- A stake account's data (200 bytes), delegated to `voter`, active since the chain began unless `deactivation`. -/
def stakeData (voter : ByteArray) (stake deactivation credits : UInt64) : ByteArray := Id.run do
  let mut b := Wire.putU64 (Wire.putU32 (ByteArray.emptyWithCapacity 200) 2) 2282880
  b := (b ++ key "staker") ++ key "staker"
  b := Sbpf.zeros b 48
  b := Wire.putU64 (Wire.putU64 (Wire.putU64 (b ++ voter) stake) 0xFFFFFFFFFFFFFFFF) deactivation
  b := Wire.putU64 (Wire.putU64 b 0x3FD0000000000000) credits
  return Sbpf.zeros b (200 - b.size)

/-- A shard (id 0) in `dir` holding `accounts`, closed. -/
def fill (dir : String) (accounts : Array Sbpf.Account) : IO Unit := do
  Sys.mkdir dir
  let mut shard ← Accounts.Shard.create dir 0 7
  let mut pending := ByteArray.empty
  for a in accounts do
    let r := Accounts.recordFrom (a.key ++ a.owner) 0 32 a.lamports Accounts.noRent 5 a.executable a.data 0 a.data.size
    let (entry, loc) ← shard.locate pending r 0
    shard ← shard.point entry (loc == Accounts.none_) (Accounts.Shard.keyOf r 0) (shard.flushed + pending.size.toUInt64)
    pending := pending ++ r
  let _ ← shard.close pending dir 0

def put (b : ByteArray) (a : Sbpf.Account) : ByteArray :=
  Wire.putU64 (Wire.putU64 (Wire.putU64 ((b ++ a.key) ++ a.owner) a.lamports) (if a.executable then 1 else 0)) a.data.size.toUInt64 ++ a.data

/-- All that `turn` returns, as bytes. -/
def returned (writes : Array Sbpf.Account) (supply : UInt64) (rows : ByteArray) (starts : Array UInt64) (next : Snapshot.EpochStakes) : ByteArray := Id.run do
  let mut b := Wire.putU64 ByteArray.empty supply
  for a in writes do
    b := put b a
  for s in starts do
    b := Wire.putU64 b s
  return (b ++ rows) ++ Snapshot.EpochStakes.toBytes next

def main : IO Unit := do
  Sys.mkdir "build"
  Sys.mkdir "build/tests"
  Sys.mkdir base
  let epoch : UInt64 := 5
  let count := 6000
  let mut votes : Array ByteArray := #[]
  let mut snapshot : Array Sbpf.Account := #[]
  for v in [0:40] do
    let vote := key s!"vote {v}"
    votes := votes.push vote
    snapshot := snapshot.push ⟨vote, Bank.voteProgram, 10000000000, voteData vote (key s!"node {v}") v 40000 (epoch - 1), false⟩
  let mut keys := ByteArray.empty
  let mut older : Array Sbpf.Account := #[]
  let mut newer : Array Sbpf.Account := #[]
  let mut held : Array Sbpf.Account := #[]
  let mut pending : Array Sbpf.Account := #[]
  let mut top : Array Sbpf.Account := #[]
  for k in [0:count] do
    let a : Sbpf.Account := ⟨key s!"stake {k}", Bank.stakeProgram, 1000000000 * (1 + (k % 50).toUInt64),
      stakeData votes[k % 40]! (900000000 * (1 + (k % 50).toUInt64)) (if k % 13 == 0 then 1 else 0xFFFFFFFFFFFFFFFF) 1000, false⟩
    keys := keys ++ a.key
    snapshot := snapshot.push a
    if k % 7 == 0 then
      older := older.push { a with lamports := a.lamports + 5000000 }
    if k % 17 == 0 then
      newer := newer.push { a with lamports := a.lamports + 6000000 }
    if k % 11 == 0 then
      held := held.push { a with lamports := a.lamports + 7000000 }
    if k % 13 == 0 then
      pending := pending.push { a with lamports := a.lamports + 8000000 }
    if k % 19 == 0 then
      top := top.push { a with lamports := a.lamports + 9000000 }
  -- (and one address listed that holds nothing)
  keys := keys ++ key "no stake account"
  fill s!"{base}/snap" snapshot
  fill s!"{base}/older" older
  fill s!"{base}/newer" newer
  let mut heldHere := Held.empty 1024
  for a in held do
    heldHere := heldHere.keep a false ByteArray.empty
  let mut below := Held.empty 1024
  for a in pending do
    below := below.keep a true ByteArray.empty
  let mut world : World := ⟨#[← Accounts.Shard.openRead s!"{base}/snap" 0 7],
    #[← Accounts.Shard.openRead s!"{base}/newer" 0 7, ← Accounts.Shard.openRead s!"{base}/older" 0 7], heldHere, #[below],
    Held.empty 1024, ByteArray.empty, AccountCache.off, Held.empty 1⟩
  for a in top do
    world := world.keep a true
  -- `peek` finds each account as `get` does
  let mut differ := 0
  let mut total : UInt64 := 0
  for k in [0:keys.size / 32] do
    let key := keys.extract (32 * k) (32 * k + 32)
    let a ← world.get key
    let b ← world.peek key
    total := total + a.lamports
    if a.key != b.key || !(same a b) then
      differ := differ + 1
  IO.println s!"{keys.size / 32} addresses, {total} lamports in all: peek and get differ on {differ}"
  -- a record that cannot be read: absent to `peek` (`get` would stop)
  fill s!"{base}/cut" #[snapshot[0]!]
  let cutLog := Accounts.Shard.path s!"{base}/cut" "accounts" 0
  let fd ← Sys.openFile cutLog 2
  Sys.truncate fd 40
  Sys.close fd
  let broken : World := ⟨#[← Accounts.Shard.openRead s!"{base}/cut" 0 7], #[], Held.empty 1024, #[], Held.empty 1024, ByteArray.empty, AccountCache.off, Held.empty 1⟩
  let lost ← broken.peek snapshot[0]!.key
  IO.println s!"a record cut short: peek finds {lost.lamports} lamports, {lost.data.size} bytes"
  -- fewer than 4,096: no reader
  IO.println s!"readers for 4,095 stake accounts: {(← readAhead world (keys.extract 0 (32 * 4095))).size}"
  let machine := Sbpf.Machine.create ⟨0, 0, 0, 0, 0⟩ 200000
  let manifest := Snapshot.parse ByteArray.empty
  -- with no process allowed to be made (setrlimit(RLIMIT_NPROC, 0), in a process of its own): no reader, the same turn
  let pid ← Sys.fork
  if pid == 0 then
    let lim := Sys.scratch 16
    Mem.store64 (Unsafe.addr lim + 24) 0
    Mem.store64 (Unsafe.addr lim + 32) 0
    let _ ← Sys.syscall 160 6 (Unsafe.addr lim + 24) 0 0 0 0
    IO.println s!"no process allowed: readers {(← readAhead world keys).size}"
    let (writes, supply, rows, starts, next) ← turn world machine manifest keys epoch 1000000000000000 99 (key "blockhash") 4096 admissionLamports
    IO.println s!"no process allowed: all the turn returns: {Hex.encode (Sha256.hash (returned writes supply rows starts next))}"
    Sys.exit 0
  let _ ← Sys.syscall 61 pid 0 0 0 0 0
  -- (orphans of this process's descendants come to it, as to init: every reader is reaped here)
  let _ ← Sys.syscall 157 36 1 0 0 0 0
  let (writes, supply, rows, starts, next) ← turn world machine manifest keys epoch 1000000000000000 99 (key "blockhash") 4096 admissionLamports
  -- no reader left: wait4(-1, WNOHANG) reaps those that ended, until it finds no child (ECHILD); 5 s at most
  let deadline := (← Sys.monoMs) + 5000
  let mut left := "some"
  while (← Sys.monoMs) < deadline do
    let r ← Sys.syscall 61 0xFFFFFFFFFFFFFFFF 0 1 0 0 0
    if Sys.isErr r && Sys.errno r == 10 then
      left := "none"
      break
  IO.println s!"processes left after the turn: {left}"
  IO.println s!"turn: {rows.size / 56} rewards over {starts.size - 1} blocks, {writes.size} accounts written, {next.voters.size} validators next; supply {supply}"
  IO.println s!"all the turn returns: {Hex.encode (Sha256.hash (returned writes supply rows starts next))}"
