import Solana.Accounts
import RunReplay

/-! An epoch's turn worked out by processes of its own (`RunReplay.turnWith` with workers, as
`replay --reward-workers K` does) returns what the turn worked out here returns, to the byte.

The stake accounts cover what the rewards can meet: stake active since the chain began, stake activating in the
epoch that ended and in the new one, stake deactivating in it and stake deactivated before it; stakes of a lamport
or a few (below any minimum); a stake whose credits are all observed already (no points); validators with a
commission of 0, 5%, 33.33% and 100%, one with no credits in the epoch, and one that does not exist; addresses
that hold nothing, an account of another program, and a stake account with no lamports. Odd amounts throughout,
so that the points' division rounds.

For each world the turn's result is printed as a hash of all it returns, worked out here (`turn`) and then by
1, 2, 3, 7 and 64 processes (more than there are stake accounts in the small worlds: some shares are empty), each
compared with the first. Then: no stake accounts at all; one validator; the turn with no process allowed to be
made (setrlimit(RLIMIT_NPROC, 0), in a process of its own), which says why and works it out here, the same; and
no process outlives the turn. (Runs as machine code only: it uses files and processes.)
-/

open RunReplay

def base : String := "build/tests/turn-workers"

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

/-- A validator's vote account data (3,762 bytes, today's layout, with a BLS key), commission `bps`, its credits
ending at `epoch` (none if `credits` is false). -/
def voteData (vote node : ByteArray) (seed : Nat) (bps : UInt64) (credits : Bool) (slot epoch : UInt64) : ByteArray := Id.run do
  let mut b := Wire.putU32 (ByteArray.emptyWithCapacity 3762) 3
  b := ((b ++ node) ++ node) ++ vote ++ vote
  b := Wire.putU64 (Wire.putU16 (Wire.putU16 b bps) 10000) 0
  b := (b.push 1 ++ Sha256.hash vote) ++ (Sha256.hash node).extract 0 16
  b := Wire.putU64 b 31
  for k in [0:31] do
    b := Wire.putU32 (Wire.putU64 (b.push 0) (slot - 30 + k.toUInt64)) (31 - k).toUInt64
  b := Wire.putU64 (b.push 1) (slot - 40)
  b := Wire.putU64 (Wire.putU64 b 1) epoch ++ node
  let n : UInt64 := if credits then epoch + 1 else 0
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

/-- A stake account's data (200 bytes), `stake` delegated to `voter` from `activation` to `deactivation`, its credits
observed `credits`. -/
def stakeData (voter : ByteArray) (stake activation deactivation credits : UInt64) : ByteArray := Id.run do
  let mut b := Wire.putU64 (Wire.putU32 (ByteArray.emptyWithCapacity 200) 2) 2282880
  b := (b ++ key "staker") ++ key "staker"
  b := Sbpf.zeros b 48
  b := Wire.putU64 (Wire.putU64 (Wire.putU64 (b ++ voter) stake) activation) deactivation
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

/-- All that the turn returns, as bytes. -/
def returned (writes : Array Sbpf.Account) (supply : UInt64) (rows : ByteArray) (starts : Array UInt64) (next : Snapshot.EpochStakes) : ByteArray := Id.run do
  let mut b := Wire.putU64 ByteArray.empty supply
  for a in writes do
    b := put b a
  for s in starts do
    b := Wire.putU64 b s
  return (b ++ rows) ++ Snapshot.EpochStakes.toBytes next

def epoch : UInt64 := 5

/-- A world of `count` stake accounts over `validators` validators (the last of them absent when there are more
than one), in the snapshot's store at `dir`; and the addresses the turn lists. -/
def world (dir : String) (count validators : Nat) : IO (World × ByteArray) := do
  let mut votes : Array ByteArray := #[]
  let mut accounts : Array Sbpf.Account := #[]
  let commissions : Array UInt64 := #[500, 0, 10000, 3333]
  for v in [0:validators] do
    let vote := key s!"{dir} vote {v}"
    votes := votes.push vote
    -- (the last of several is not there; the fifth has no credits)
    if validators == 1 || v + 1 < validators then
      accounts := accounts.push ⟨vote, Bank.voteProgram, 10000000000 + v.toUInt64 * 7,
        voteData vote (key s!"{dir} node {v}") v commissions[v % 4]! (v % 5 != 4) 40000 (epoch - 1), false⟩
  let mut keys := ByteArray.empty
  for k in [0:count] do
    let voter := votes[k % validators]!
    -- what kind of stake: active since the chain began, activating, deactivating, deactivated, a lamport, all
    -- its credits observed
    let kind := k % 9
    let stake : UInt64 := if kind == 4 then 1 else if kind == 5 then 3 else 900000007 * (1 + (k % 50).toUInt64) + k.toUInt64
    let activation : UInt64 := if kind == 1 then epoch - 1 else if kind == 2 then epoch else if kind == 3 then 2 else 0xFFFFFFFFFFFFFFFF
    let deactivation : UInt64 := if kind == 6 then epoch - 1 else if kind == 7 then 2 else 0xFFFFFFFFFFFFFFFF
    let credits : UInt64 := if kind == 8 then 0xFFFFFFFF else 1000 + (k % 3).toUInt64
    let a : Sbpf.Account := ⟨key s!"{dir} stake {k}", Bank.stakeProgram, stake + 2282880 + (k % 11).toUInt64 * 1000003,
      stakeData voter stake activation deactivation credits, false⟩
    keys := keys ++ a.key
    accounts := accounts.push a
  -- (addresses that are not delegated stake: nothing there, another program's account, no lamports)
  if count != 0 then
    let other := key s!"{dir} other"
    accounts := accounts.push ⟨other, Bank.voteProgram, 5000000000, stakeData votes[0]! 1000000000 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF 1000, false⟩
    let empty := key s!"{dir} no lamports"
    accounts := accounts.push ⟨empty, Bank.stakeProgram, 0, stakeData votes[0]! 1000000000 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF 1000, false⟩
    keys := ((keys ++ key s!"{dir} nothing") ++ other) ++ empty
  fill dir accounts
  let w : World := ⟨#[← Accounts.Shard.openRead dir 0 7], #[], Held.empty 1024, #[], Held.empty 1024, ByteArray.empty, AccountCache.off, Held.empty 1⟩
  return (w, keys)

/-- The turn of `w` by `workers` processes (worked out here, as `turn` does, for 0), as a hash of all it returns, and a line saying so. -/
def turnBy (w : World) (keys : ByteArray) (workers : Nat) : IO (String × String) := do
  let machine := Sbpf.Machine.create ⟨0, 0, 0, 0, 0⟩ 200000
  let manifest := Snapshot.parse ByteArray.empty
  let (writes, supply, rows, starts, next) ← turnWith workers false 0 w machine manifest keys epoch 1000000000000000 99 (key "blockhash") 64 admissionLamports
  let h := Hex.encode (Sha256.hash (returned writes supply rows starts next))
  return (h, s!"{rows.size / 56} rewards over {starts.size - 1} blocks, {writes.size} accounts written, {next.voters.size} validators next")

/-- The turn of `w` here, then by each of `ks` processes: each the same? -/
def compare (name : String) (w : World) (keys : ByteArray) (ks : Array Nat) : IO Unit := do
  let (here, what) ← turnBy w keys 0
  IO.println s!"{name}: {keys.size / 32} addresses; here: {what}; {here}"
  for k in ks do
    let (h, _) ← turnBy w keys k
    IO.println s!"{name}: in {k} processes: {if h == here then "the same" else s!"DIFFERS: {h}"}"

def main : IO Unit := do
  Sys.mkdir "build"
  Sys.mkdir "build/tests"
  Sys.mkdir base
  -- (orphans of this process's descendants come to it, as to init: every process is reaped here)
  let _ ← Sys.syscall 157 36 1 0 0 0 0
  let (big, bigKeys) ← world s!"{base}/big" 3000 12
  compare "3,000 stake accounts, 12 validators" big bigKeys #[1, 2, 3, 7, 64]
  let (small, smallKeys) ← world s!"{base}/small" 20 6
  compare "20 stake accounts, 6 validators" small smallKeys #[1, 2, 3, 7, 64]
  let (one, oneKeys) ← world s!"{base}/one" 45 1
  compare "45 stake accounts, one validator" one oneKeys #[1, 3, 64]
  let (none_, noneKeys) ← world s!"{base}/none" 0 1
  compare "no stake accounts" none_ noneKeys #[1, 3]
  -- with no process allowed to be made: it says why, and works it out here, the same
  let pid ← Sys.fork
  if pid == 0 then
    let lim := Sys.scratch 16
    Mem.store64 (Unsafe.addr lim + 24) 0
    Mem.store64 (Unsafe.addr lim + 32) 0
    let _ ← Sys.syscall 160 6 (Unsafe.addr lim + 24) 0 0 0 0
    let (here, _) ← turnBy big bigKeys 0
    let (h, _) ← turnBy big bigKeys 3
    IO.println s!"no process allowed: in 3 processes: {if h == here then "the same" else s!"DIFFERS: {h}"}"
    Sys.exit 0
  let _ ← Sys.syscall 61 pid 0 0 0 0 0
  -- no process left: wait4(-1, WNOHANG) reaps those that ended, until it finds no child (ECHILD); 5 s at most
  let deadline := (← Sys.monoMs) + 5000
  let mut left := "some"
  while (← Sys.monoMs) < deadline do
    let r ← Sys.syscall 61 0xFFFFFFFFFFFFFFFF 0 1 0 0 0
    if Sys.isErr r && Sys.errno r == 10 then
      left := "none"
      break
  IO.println s!"processes left after the turns: {left}"
