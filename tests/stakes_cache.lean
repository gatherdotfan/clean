import Solana.Accounts
import RunReplay

/-! An epoch's turn with the stake and vote accounts kept in memory (`StakesCache`, `replay --stakes-cache`)
returns what the turn reading them from the world returns, to the byte, as the world changes.

A world of stake accounts in a store (as tests/turn_workers.lean makes it: active, activating, deactivating,
deactivated stake, stakes of a lamport, credits all observed, validators with commissions of 0 to 100%, one with no
credits, one absent; addresses holding nothing, another program's account, a stake account with no lamports), and
a vote account no delegation names yet. The cache is made from it (`RunReplay.buildStakes`), and each turn below is
worked out from the world alone, with the cache, and with the cache in 3 processes (`--reward-workers 3`), each
compared with the first; with how many accounts the cache gave, how many blocks not yet final did, and how many
were read from the world.

1. As it was made.
2. After a block made final (`World.settle`, and `StakesCache.settle` as replay does): a stake account
   deactivated, one withdrawn to nothing, one delegated anew to another validator, one whose stake grew, the one
   with no lamports funded, the other program's account taken by the system program, a new stake account at an
   address never listed, one delegated to the validator no delegation named (its vote account only read in the
   block), a validator's lamports and commission changed, one left with too few lamports to be admitted, and a new
   validator made in the block.
3. With two blocks not yet final above it (one below, sealed, one at the top): more of the same, the cache not told.
4. With an address listed that the cache never saw (read from the world, and counted).
5. A cache made anew from the world of 2 (as a restart from a state saved there makes it): every stake account
   the same as the one kept up to date, and the same turn.
(Runs as machine code only: it uses files, processes and memory of its own.)
-/

open RunReplay

def base : String := "build/tests/stakes-cache"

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

def vote (v : Nat) : ByteArray := key s!"vote {v}"

def voteAccount (v : Nat) (bps : UInt64) (lamports : UInt64) : Sbpf.Account :=
  ⟨vote v, Bank.voteProgram, lamports, voteData (vote v) (key s!"node {v}") v bps (v % 5 != 4) 40000 (epoch - 1), false⟩

def stakeKey (k : Nat) : ByteArray := key s!"stake {k}"

def stakeAccount (k : Nat) (voter : ByteArray) (stake activation deactivation : UInt64) : Sbpf.Account :=
  ⟨stakeKey k, Bank.stakeProgram, stake + 2282880 + (k % 11).toUInt64 * 1000003, stakeData voter stake activation deactivation (1000 + (k % 3).toUInt64), false⟩

def validators : Nat := 12
def count : Nat := 3000

/-- The world of 1: its store at `dir`, the stake accounts listed in it. -/
def world (dir : String) : IO World := do
  let mut accounts : Array Sbpf.Account := #[]
  let commissions : Array UInt64 := #[500, 0, 10000, 3333]
  -- (the last validator is not there; validator 12, which no delegation names, is)
  for v in [0:validators + 1] do
    if v + 1 != validators then
      accounts := accounts.push (voteAccount v commissions[v % 4]! (10000000000 + v.toUInt64 * 7))
  let mut keys := ByteArray.empty
  for k in [0:count] do
    let voter := vote (k % validators)
    let kind := k % 9
    let stake : UInt64 := if kind == 4 then 1 else if kind == 5 then 3 else 900000007 * (1 + (k % 50).toUInt64) + k.toUInt64
    let activation : UInt64 := if kind == 1 then epoch - 1 else if kind == 2 then epoch else if kind == 3 then 2 else 0xFFFFFFFFFFFFFFFF
    let deactivation : UInt64 := if kind == 6 then epoch - 1 else if kind == 7 then 2 else 0xFFFFFFFFFFFFFFFF
    let a := stakeAccount k voter stake activation deactivation
    keys := keys ++ a.key
    accounts := accounts.push a
  let other := key "other"
  accounts := accounts.push ⟨other, Bank.voteProgram, 5000000000, stakeData (vote 0) 1000000000 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF 1000, false⟩
  let empty := key "no lamports"
  accounts := accounts.push ⟨empty, Bank.stakeProgram, 0, stakeData (vote 0) 1000000000 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF 1000, false⟩
  -- (a stake account in the store that no list names, until 4)
  accounts := accounts.push (stakeAccount 99999 (vote 1) 7000000001 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF)
  keys := ((keys ++ key "nothing") ++ other) ++ empty
  fill dir accounts
  let w := World.over #[← Accounts.Shard.openRead dir 0 7] #[] (Held.empty 1024)
  return { w with stakeKeys := keys }

/-- A block's changes: `changed` kept as changed, `read` as only read, `staked` noted as stake accounts changed. -/
def layer (changed read : Array Sbpf.Account) (staked : Array ByteArray) : Held := Id.run do
  let mut l := Held.empty 1024
  for a in read do
    l := l.keep a false ByteArray.empty
  for a in changed do
    l := l.keep a true ByteArray.empty
  for k in staked do
    l := l.staked k
  return l

/-- The turn of `w` (with the stakes cache `sc`, 0 for none; in `workers` processes), as a hash of all it returns. -/
def turnBy (w : World) (sc : UInt64) (workers : Nat) : IO (String × String) := do
  let machine := Sbpf.Machine.create ⟨0, 0, 0, 0, 0⟩ 200000
  let manifest := Snapshot.parse ByteArray.empty
  let keys := Epoch.distinct (w.allStakeKeys manifest)
  let (writes, supply, rows, starts, next) ← turnCached sc workers false 0 w machine manifest keys epoch 1000000000000000 99 (key "blockhash") 64 admissionLamports
  let h := Hex.encode (Sha256.hash (returned writes supply rows starts next))
  return (h, s!"{keys.size / 32} addresses, {rows.size / 56} rewards, {writes.size} accounts written, {next.voters.size} validators next")

/-- What the cache gave the last turn. -/
def asked (sc : UInt64) : IO String := do
  return s!"stake accounts {← StakesCache.counter sc StakesCache.cHits} from the cache, {← StakesCache.counter sc StakesCache.cAbove} from blocks not final, {← StakesCache.counter sc StakesCache.cFallback} read; validators {← StakesCache.counter sc StakesCache.cVHits}, {← StakesCache.counter sc StakesCache.cVAbove}, {← StakesCache.counter sc StakesCache.cVFallback}"

/-- The turn of `w` from the world, then with the cache, here and in 3 processes: each the same? -/
def compare (name : String) (w : World) (sc : UInt64) : IO Unit := do
  let (plain, what) ← turnBy w 0 0
  IO.println s!"{name}: {what}"
  let (cached, _) ← turnBy w sc 0
  IO.println s!"{name}: with the cache: {if cached == plain then "the same" else s!"DIFFERS: {cached} from {plain}"}; {← asked sc}"
  let (split, _) ← turnBy w sc 3
  IO.println s!"{name}: with the cache, in 3 processes: {if split == plain then "the same" else s!"DIFFERS: {split} from {plain}"}"

/-- Whether two caches say the same of a stake account. -/
def sameStake (a b : Option (Option (Epoch.Delegation × UInt64 × Nat))) : Bool :=
  match a with
  | none => false
  | some none => (match b with | some none => true | _ => false)
  | some (some x) =>
    match b with
    | some (some y) =>
      let (d, l, n) := x
      let (e, m, o) := y
      d.voter == e.voter && d.stake == e.stake && d.activation == e.activation && d.deactivation == e.deactivation
        && d.credits == e.credits && l == m && n == o
    | _ => false

def withData (a : Sbpf.Account) (data : ByteArray) : Sbpf.Account := { a with data := data }

def main : IO Unit := do
  Sys.mkdir "build"
  Sys.mkdir "build/tests"
  Sys.mkdir base
  -- (orphans of this process's descendants come to it, as to init: every process is reaped here)
  let _ ← Sys.syscall 157 36 1 0 0 0 0
  let w0 ← world s!"{base}/store"
  let manifest := Snapshot.parse ByteArray.empty
  let (sc, _) ← buildStakes w0 manifest
  IO.println s!"made: {← StakesCache.count sc} stake accounts, {← StakesCache.voteCount sc} validators' accounts"
  compare "1, as made" w0 sc
  -- ---- 2: a block made final
  let s0 ← w0.get (stakeKey 0)
  let s1 ← w0.get (stakeKey 1)
  let s2 ← w0.get (stakeKey 2)
  let s10 ← w0.get (stakeKey 10)
  let s13 ← w0.get (stakeKey 13)
  let noLamports ← w0.get (key "no lamports")
  let other ← w0.get (key "other")
  let v0 ← w0.get (vote 0)
  let v1 ← w0.get (vote 1)
  let v12 ← w0.get (vote 12)
  let changed : Array Sbpf.Account := #[
    -- deactivated in the epoch that ended
    withData s0 (Sbpf.storeAt s0.data 172 8 (epoch - 1)),
    -- withdrawn to nothing
    { s1 with lamports := 0 },
    -- delegated anew, to the validator made in this block
    withData s2 ((vote 20).copySlice 0 (Sbpf.storeAt s2.data 164 8 (epoch - 1)) 124 32),
    -- more stake
    withData s10 (Sbpf.storeAt s10.data 156 8 (Wire.u64 s10.data 156 + 123456789)),
    -- delegated to the validator no delegation named: its vote account only read
    withData s13 ((vote 12).copySlice 0 s13.data 124 32),
    -- funded
    { noLamports with lamports := 1000000000 + 2282880 },
    -- taken by the system program
    { other with owner := Sbpf.systemProgram, data := ByteArray.empty },
    -- a new stake account
    stakeAccount 5000 (vote 3) 4000000003 (epoch - 1) 0xFFFFFFFFFFFFFFFF,
    -- a validator's lamports and commission (bytes 132, 133)
    { v0 with lamports := v0.lamports + 777, data := Sbpf.storeAt v0.data 132 2 4200 },
    -- a validator left with too few lamports to be admitted
    { v1 with lamports := 1000 },
    -- a validator made in the block
    voteAccount 20 900 20000000000]
  let l1 := layer changed #[v12] #[stakeKey 0, stakeKey 1, stakeKey 2, stakeKey 10, stakeKey 13, key "no lamports", stakeKey 5000]
  let w1 := w0.settle l1
  let ok ← StakesCache.settle sc l1.accounts l1.unsaved
  IO.println s!"2: block made final taken in: {ok}; {← StakesCache.count sc} stake accounts, {← StakesCache.voteCount sc} validators' accounts"
  compare "2, a block made final" w1 sc
  -- ---- 3: two blocks not yet final above it
  let s3 ← w1.get (stakeKey 3)
  let s5000 ← w1.get (stakeKey 5000)
  let v2 ← w1.get (vote 2)
  let below := (layer #[{ s3 with lamports := 0 }, withData s5000 (Sbpf.storeAt s5000.data 172 8 0xFFFFFFFFFFFFFFFF),
    { v2 with lamports := 5 }] #[] #[stakeKey 3, stakeKey 5000]).seal
  let s4 ← w1.get (stakeKey 4)
  let s3b := stakeAccount 3 (vote 5) 6000000007 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF
  let top := layer #[withData s4 ((vote 21).copySlice 0 s4.data 124 32), s3b, voteAccount 21 100 30000000000,
    stakeAccount 6000 (vote 21) 8000000009 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF] #[] #[stakeKey 4, stakeKey 3, stakeKey 6000]
  compare "3, blocks not yet final above it" { w1 with below := #[below], top := top } sc
  -- ---- 4: an address the cache never saw
  compare "4, an address the cache never saw" { w1 with stakeKeys := w1.stakeKeys ++ stakeKey 99999 } sc
  -- ---- 5: made anew from the world of 2
  let (again, _) ← buildStakes w1 manifest
  let keys := Epoch.distinct (w1.allStakeKeys manifest)
  let mut differ := 0
  for k in [0:keys.size / 32] do
    let a ← StakesCache.stakeOf sc (keys.extract (32 * k) (32 * k + 32))
    let b ← StakesCache.stakeOf again (keys.extract (32 * k) (32 * k + 32))
    if !(sameStake a b) then
      differ := differ + 1
  IO.println s!"5, made anew: {keys.size / 32} stake accounts, {differ} differing from the cache kept up to date"
  compare "5, made anew" w1 again
