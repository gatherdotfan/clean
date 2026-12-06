import Solana.Accounts
import RunReplay

/-! The processes that read ahead of an epoch's turn (`RunReplay.readAhead`) change nothing it works out.

`turn` reads every stake account, one after another; with thousands of them, `readers` processes first read
them too, each a share, so that the store's pages are in memory when `turn` reaches them. They read with
`World.peek`, which must find every account where `World.get` does: as held in memory, as a log of changes has
it, or as the snapshot's store does. And they must all be gone once `turn` is through.

Here 6,000 stake accounts, delegated to 40 validators, lie in the snapshot's store; every seventh has a newer
version in a log of changes, and every eleventh one held in memory. The turn's result is printed as a hash of
all it returns: the same as main's, before the readers were added (tests/expected was made by main's `turn`
on this input). (Runs as machine code only: it uses files and processes.) -/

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
  let mut newer : Array Sbpf.Account := #[]
  let mut held : Array Sbpf.Account := #[]
  for k in [0:count] do
    let a : Sbpf.Account := ⟨key s!"stake {k}", Bank.stakeProgram, 1000000000 * (1 + (k % 50).toUInt64),
      stakeData votes[k % 40]! (900000000 * (1 + (k % 50).toUInt64)) (if k % 13 == 0 then 1 else 0xFFFFFFFFFFFFFFFF) 1000, false⟩
    keys := keys ++ a.key
    snapshot := snapshot.push a
    if k % 7 == 0 then
      newer := newer.push { a with lamports := a.lamports + 5000000 }
    if k % 11 == 0 then
      held := held.push { a with lamports := a.lamports + 7000000 }
  -- (and one address listed that holds nothing)
  keys := keys ++ key "no stake account"
  fill s!"{base}/snap" snapshot
  fill s!"{base}/log" newer
  let mut world : World := ⟨#[← Accounts.Shard.openRead s!"{base}/snap" 0 7], #[← Accounts.Shard.openRead s!"{base}/log" 0 7],
    Held.empty 1024, #[], Held.empty 1024, ByteArray.empty⟩
  for a in held do
    world := world.keep a true
  -- `peek` finds each account as `get` does
  let mut differ := 0
  for k in [0:keys.size / 32] do
    let key := keys.extract (32 * k) (32 * k + 32)
    let a ← world.get key
    let b ← world.peek key
    if a.key != b.key || !(same a b) then
      differ := differ + 1
  IO.println s!"{keys.size / 32} addresses: peek and get differ on {differ}"
  let machine := Sbpf.Machine.create ⟨0, 0, 0, 0, 0⟩ 200000
  let manifest := Snapshot.parse ByteArray.empty
  let (writes, supply, rows, starts, next) ← turn world machine manifest keys epoch 1000000000000000 99 (key "blockhash") 4096
  -- (no process of this one's left: wait4(-1, WNOHANG) finds no child, ECHILD)
  let r ← Sys.syscall 61 0xFFFFFFFFFFFFFFFF 0 1 0 0 0
  IO.println s!"processes left after the turn: {if Sys.isErr r && Sys.errno r == 10 then "none" else s!"some ({r})"}"
  let mut b := Wire.putU64 ByteArray.empty supply
  for a in writes do
    b := put b a
  for s in starts do
    b := Wire.putU64 b s
  b := (b ++ rows) ++ Snapshot.EpochStakes.toBytes next
  IO.println s!"turn: {rows.size / 56} rewards over {starts.size - 1} blocks, {writes.size} accounts written, {next.voters.size} validators next; supply {supply}"
  IO.println s!"all it returns: {Hex.encode (Sha256.hash b)}"
