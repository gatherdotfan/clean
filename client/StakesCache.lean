import Sys
import Encoding.Base58
import Solana.Wire
import Solana.SbpfBase
import Solana.Epoch

/-!
# Stake and vote accounts kept in memory for the epoch's turn (`--stakes-cache`)

At an epoch's first block `RunReplay.turnWith` reads every stake account that may be delegated, and the vote
account of each validator they are delegated to: on mainnet 1.3 million accounts, most of them in pages of the
store of their own that are not in memory (80 s at the start of epoch 1107). As Agave keeps its `Stakes` cache
(runtime/src/stakes.rs: `StakesCache::check_and_store`, called for every account a block stores), this keeps what
the turn reads of them in memory, updated as each block's changes are made final, so that the turn reads none of
them from the store.

It holds what the final world holds, as `RunReplay.World.get` would give it with no block above the final ones:
- for each address of a stake account, what the turn takes from it: whether it is delegated stake (owned by the
  stake program, lamports, `Epoch.delegated`), and then its delegation (`Epoch.delegation`), its lamports and the
  size of its data (for the least it must hold);
- for each vote account, and each address a delegation names, the whole account (the turn writes it back).

It is made once at the start, by reading every stake account the run lists (`RunReplay.World.allStakeKeys`) and the
account of every validator delegated to, and then changed at each block made final (`settle`): every account the
block changed that is here already, or is owned by the stake or vote program. Accounts a block only read are as
the final world has them, and are passed over. A turn asks the blocks not yet final under it first, and reads
from the world only what is not here (counted, `cFallback`): so it gives what `World.get` gives, whether or not
this is here.

It lies in memory of its own, outside the Lean heap (mapped private: processes forked for a turn's shares,
`--reward-workers`, see it as it was at the fork), at the address of its header, which is all `RunReplay` keeps
(`Options.stakesCache`, 0: none). Records lie in arrays by position; each array has a table of where each address
is, open-addressed (a slot holds 32 bits of the address above the position + 1, as `RunReplay.heldAt`'s), at most
half full. Arrays and tables grow by doubling. A vote account's data lies in an arena, rewritten where it is when
it is no longer than the room it was given (vote accounts keep their size), else written anew at its end.

Bytes a stake account takes: its record (112) and its share of the table (8 a slot, at most half full: 16 to
32), and nothing on the Lean heap: about 130 to 150 bytes, 175 to 200 MB for mainnet's 1.35 million. A vote
account takes its record (104), its data (3,762 today) and its share of the table: about 4 KB, 8 MB for 2,000.
Measured (deploy/ec2/bench/epoch_turn.lean `cached`, 1,350,002 stake accounts and 2,002 validators): 183 MB, made
in 3.0 to 3.5 s with the store in memory (32 processes reading ahead, `RunReplay.buildStakes`); from a cold store
it takes as long as the turn's reads would have.

The turn takes a stake account from its record in place (`findStakeAt`, `stakeRecordAt`): nothing of it is copied
to the Lean heap, and the turn keeps it as numbers (`RunReplay.turnFlat`).
-/

namespace StakesCache

/-- The stake program (`Bank.stakeProgram`). -/
def stakeProgram : ByteArray := Base58.decode "Stake11111111111111111111111111111111111111"

/-- The vote program (`Bank.voteProgram`). -/
def voteProgram : ByteArray := Base58.decode "Vote111111111111111111111111111111111111111"

def notFound : UInt64 := 0xFFFFFFFFFFFFFFFF

-- ---- the header: where everything is, and counters
def hMagic : UInt64 := 0
def hCount : UInt64 := 8
def hCap : UInt64 := 16
def hRecs : UInt64 := 24
def hTable : UInt64 := 32
def hSlots : UInt64 := 40
def hVCount : UInt64 := 48
def hVCap : UInt64 := 56
def hVRecs : UInt64 := 64
def hVTable : UInt64 := 72
def hVSlots : UInt64 := 80
def hArena : UInt64 := 88
def hUsed : UInt64 := 96
def hRoom : UInt64 := 104
/-- counters (`cStakes` on: words from here) -/
def hCounters : UInt64 := 128
def headerBytes : UInt64 := 4096
def magic : UInt64 := 0x3130534B4154534C

/-- Counters: stake accounts and vote accounts changed by blocks made final (`settle`, since the start); of what the
last turn asked (`restart`), how many were found here, in a block not yet final, or read from the world. -/
def cSettled : UInt64 := 0
def cVSettled : UInt64 := 1
def cHits : UInt64 := 2
def cAbove : UInt64 := 3
def cFallback : UInt64 := 4
def cVHits : UInt64 := 5
def cVAbove : UInt64 := 6
def cVFallback : UInt64 := 7
def counters : UInt64 := 8

/-- A stake account's record: its address (0), its validator (32), its stake (64), activation (72) and
deactivation (80) epochs, credits observed (88), lamports (96), and at 104 the size of its data (low 32 bits)
and whether it is delegated stake (high: 2 if it is, 1 if not). -/
def stakeRecord : UInt64 := 112

/-- A vote account's record: its address (0), owner (32), lamports (64), where its data is in the arena (72),
its size (80) and the room it has there (88), and 1 if it is executable (96). -/
def voteRecord : UInt64 := 104

/-- mmap(NULL, len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0): pages made as they
are first written; 0 if it could not be had. -/
def mapped (len : UInt64) : IO UInt64 := do
  let p ← Sys.syscall 9 0 len 3 0x4022 0xFFFFFFFFFFFFFFFF 0
  return if Sys.isErr p then 0 else p

/-- mremap(p, old, new, MREMAP_MAYMOVE): the memory at `p` grown to `new` bytes, perhaps moved; 0 if it could not be. -/
def remapped (p old new : UInt64) : IO UInt64 := do
  let q ← Sys.syscall 25 p old new 1 0 0
  return if Sys.isErr q then 0 else q

@[inline] def tagOf (w24 : UInt64) : UInt64 := w24 &&& 0xFFFFFFFF00000000

/-- Where in a table of `size` slots (a power of two) the search for an address starts, from its bytes 16 to 24. -/
@[inline] def homeOf (w16 size : UInt64) : UInt64 := ((w16 * 0x9E3779B97F4A7C15) >>> 32) &&& (size - 1)

/-- Whether the 32 bytes at `p` are `key`'s. -/
def sameKey (p : UInt64) (key : ByteArray) : IO Bool := do
  if (← Mem.load64 p) != Wire.u64 key 0 then return false
  if (← Mem.load64 (p + 8)) != Wire.u64 key 8 then return false
  if (← Mem.load64 (p + 16)) != Wire.u64 key 16 then return false
  return (← Mem.load64 (p + 24)) == Wire.u64 key 24

/-- The position of `key` among the records at `recs` (`rec` bytes each) by the table at `table` of `size` slots, or
`notFound`. -/
def findIn (table size recs rec : UInt64) (key : ByteArray) : IO UInt64 := do
  if size == 0 then
    return notFound
  let tag := tagOf (Wire.u64 key 24)
  let mut i := homeOf (Wire.u64 key 16) size
  let mut n : UInt64 := 0
  while n < size do
    n := n + 1
    let s ← Mem.load64 (table + 8 * i)
    if s == 0 then
      return notFound
    if tagOf s == tag then
      let p := (s &&& 0xFFFFFFFF) - 1
      if ← sameKey (recs + rec * p) key then
        return p
    i := (i + 1) &&& (size - 1)
  return notFound

/-- `findIn` of the 32 bytes at address `k` (in memory that holds them whole). -/
def findAt (table size recs rec k : UInt64) : IO UInt64 := do
  if size == 0 then
    return notFound
  let w0 ← Mem.load64 k
  let w8 ← Mem.load64 (k + 8)
  let w16 ← Mem.load64 (k + 16)
  let w24 ← Mem.load64 (k + 24)
  let tag := tagOf w24
  let mut i := homeOf w16 size
  let mut n : UInt64 := 0
  while n < size do
    n := n + 1
    let s ← Mem.load64 (table + 8 * i)
    if s == 0 then
      return notFound
    if tagOf s == tag then
      let p := (s &&& 0xFFFFFFFF) - 1
      let r := recs + rec * p
      if (← Mem.load64 r) == w0 && (← Mem.load64 (r + 8)) == w8 && (← Mem.load64 (r + 16)) == w16
          && (← Mem.load64 (r + 24)) == w24 then
        return p
    i := (i + 1) &&& (size - 1)
  return notFound

/-- Links the record at position `p` (its address in its first 32 bytes) into the table at `table` of `size`
slots, which has no slot for that address yet and room. -/
def linkIn (table size recs rec p : UInt64) : IO Unit := do
  let r := recs + rec * p
  let tag := tagOf (← Mem.load64 (r + 24))
  let mut i := homeOf (← Mem.load64 (r + 16)) size
  let mut n : UInt64 := 0
  while n < size do
    n := n + 1
    if (← Mem.load64 (table + 8 * i)) == 0 then
      Mem.store64 (table + 8 * i) (tag ||| (p + 1))
      return
    i := (i + 1) &&& (size - 1)

/-- A new table for the `count` records at `recs`, of `size` slots; 0 if there is no memory for it. -/
def tableFor (size recs rec count : UInt64) : IO UInt64 := do
  let t ← mapped (8 * size)
  if t == 0 then
    return 0
  let mut p : UInt64 := 0
  while p < count do
    linkIn t size recs rec p
    p := p + 1
  return t

/-- The least power of two, at least 1024, with at least twice `n` slots. -/
def slotsFor (n : UInt64) : UInt64 := Id.run do
  let mut s : UInt64 := 1024
  while s < 2 * n + 2 && s < 0x80000000 do
    s := 2 * s
  return s

/-- A cache with room for `stakes` stake accounts and `votes` vote accounts to start with (each grows as needed):
the address of its header, or 0 if there is no memory for it. -/
def create (stakes votes : Nat) : IO UInt64 := do
  let h ← mapped headerBytes
  if h == 0 then
    return 0
  let cap := max 1024 stakes.toUInt64
  let vcap := max 256 votes.toUInt64
  let slots := slotsFor cap
  let vslots := slotsFor vcap
  let room := 4096 * vcap
  let recs ← mapped (stakeRecord * cap)
  let table ← mapped (8 * slots)
  let vrecs ← mapped (voteRecord * vcap)
  let vtable ← mapped (8 * vslots)
  let arena ← mapped room
  if recs == 0 || table == 0 || vrecs == 0 || vtable == 0 || arena == 0 then
    return 0
  Mem.store64 (h + hMagic) magic
  Mem.store64 (h + hCap) cap
  Mem.store64 (h + hRecs) recs
  Mem.store64 (h + hTable) table
  Mem.store64 (h + hSlots) slots
  Mem.store64 (h + hVCap) vcap
  Mem.store64 (h + hVRecs) vrecs
  Mem.store64 (h + hVTable) vtable
  Mem.store64 (h + hVSlots) vslots
  Mem.store64 (h + hArena) arena
  Mem.store64 (h + hRoom) room
  return h

/-- Whether there is a cache at `h` to rely on: one was made (`h` is not 0) and has had memory for all it was given. -/
def on (h : UInt64) : IO Bool := do
  if h == 0 then
    return false
  return (← Mem.load64 (h + hMagic)) == magic

/-- No longer to be relied on (it had no memory for something it was given): the turn reads from the world. -/
def drop (h : UInt64) : IO Unit := Mem.store64 (h + hMagic) 0

def count (h : UInt64) : IO UInt64 := Mem.load64 (h + hCount)
def voteCount (h : UInt64) : IO UInt64 := Mem.load64 (h + hVCount)

/-- The bytes it has mapped (pages never written are not made, so what it holds is at most this). -/
def bytes (h : UInt64) : IO UInt64 := do
  return headerBytes + stakeRecord * (← Mem.load64 (h + hCap)) + 8 * (← Mem.load64 (h + hSlots))
    + voteRecord * (← Mem.load64 (h + hVCap)) + 8 * (← Mem.load64 (h + hVSlots)) + (← Mem.load64 (h + hRoom))

/-- The bytes its records, tables and data use now. -/
def used (h : UInt64) : IO UInt64 := do
  return stakeRecord * (← count h) + 8 * (← Mem.load64 (h + hSlots))
    + voteRecord * (← voteCount h) + 8 * (← Mem.load64 (h + hVSlots)) + (← Mem.load64 (h + hUsed))

def bump (h k : UInt64) : IO Unit := do
  let at_ := h + hCounters + 8 * k
  Mem.store64 at_ ((← Mem.load64 at_) + 1)

def add (h k v : UInt64) : IO Unit := do
  let at_ := h + hCounters + 8 * k
  Mem.store64 at_ ((← Mem.load64 at_) + v)

def counter (h k : UInt64) : IO UInt64 := Mem.load64 (h + hCounters + 8 * k)

/-- Counts a turn's asking from 0 (`cHits` on). -/
def restart (h : UInt64) : IO Unit := do
  for k in [cHits.toNat:counters.toNat] do
    Mem.store64 (h + hCounters + 8 * k.toUInt64) 0

/-- The position of the stake account at `key`, or `notFound`. -/
def findStake (h : UInt64) (key : ByteArray) : IO UInt64 := do
  findIn (← Mem.load64 (h + hTable)) (← Mem.load64 (h + hSlots)) (← Mem.load64 (h + hRecs)) stakeRecord key

/-- The position of the vote account at `key`, or `notFound`. -/
def findVote (h : UInt64) (key : ByteArray) : IO UInt64 := do
  findIn (← Mem.load64 (h + hVTable)) (← Mem.load64 (h + hVSlots)) (← Mem.load64 (h + hVRecs)) voteRecord key

/-- `findStake` of the 32 bytes at address `k`. -/
def findStakeAt (h k : UInt64) : IO UInt64 := do
  findAt (← Mem.load64 (h + hTable)) (← Mem.load64 (h + hSlots)) (← Mem.load64 (h + hRecs)) stakeRecord k

/-- `findVote` of the 32 bytes at address `k`. -/
def findVoteAt (h k : UInt64) : IO UInt64 := do
  findAt (← Mem.load64 (h + hVTable)) (← Mem.load64 (h + hVSlots)) (← Mem.load64 (h + hVRecs)) voteRecord k

/-- The address of the record of the stake account at position `p` (until the next `putStake`). -/
def stakeRecordAt (h p : UInt64) : IO UInt64 := do
  return (← Mem.load64 (h + hRecs)) + stakeRecord * p

/-- A new record for `key` among those at header words `hc` (count), `hk` (capacity), `hr` (records), `ht` (table),
`hs` (slots), of `rec` bytes, linked; its position, or `notFound` if there is no memory for it. -/
def added (h hc hk hr ht hs rec : UInt64) (key : ByteArray) : IO UInt64 := do
  let n ← Mem.load64 (h + hc)
  -- (the records full: twice the room, perhaps elsewhere; the table is of positions, which stay)
  if n >= (← Mem.load64 (h + hk)) then
    let cap ← Mem.load64 (h + hk)
    let r ← remapped (← Mem.load64 (h + hr)) (rec * cap) (2 * rec * cap)
    if r == 0 then
      return notFound
    Mem.store64 (h + hr) r
    Mem.store64 (h + hk) (2 * cap)
  -- (the table more than half full with it: one twice the size, the old one given back)
  let slots ← Mem.load64 (h + hs)
  if 2 * (n + 1) > slots then
    let t ← tableFor (2 * slots) (← Mem.load64 (h + hr)) rec n
    if t == 0 then
      return notFound
    Sys.unmap (← Mem.load64 (h + ht)) (8 * slots)
    Mem.store64 (h + ht) t
    Mem.store64 (h + hs) (2 * slots)
  let recs ← Mem.load64 (h + hr)
  Mem.copy (recs + rec * n) (Unsafe.addr key + 24) 32
  linkIn (← Mem.load64 (h + ht)) (← Mem.load64 (h + hs)) recs rec n
  Mem.store64 (h + hc) (n + 1)
  return n

/-- Whether `a` is delegated stake, as the turn takes it: owned by the stake program, with lamports, delegated. -/
@[inline] def isDelegated (a : Sbpf.Account) : Bool :=
  a.owner == stakeProgram && a.lamports != 0 && Epoch.delegated a.data

/-- Puts the stake account `a` here, as it is now (replacing what was here for its address). False if there is no
memory for it (the cache can then no longer be relied on). -/
def putStake (h : UInt64) (a : Sbpf.Account) : IO Bool := do
  let mut p ← findStake h a.key
  if p == notFound then
    p ← added h hCount hCap hRecs hTable hSlots stakeRecord a.key
    if p == notFound then
      return false
  let r := (← Mem.load64 (h + hRecs)) + stakeRecord * p
  if isDelegated a then
    let d := Epoch.delegation a.data
    Mem.copy (r + 32) (Unsafe.addr d.voter + 24) 32
    Mem.store64 (r + 64) d.stake
    Mem.store64 (r + 72) d.activation
    Mem.store64 (r + 80) d.deactivation
    Mem.store64 (r + 88) d.credits
    let size : UInt64 := a.data.size.toUInt64 &&& 0xFFFFFFFF
    Mem.store64 (r + 104) (size ||| ((2 : UInt64) <<< 32))
  else
    Mem.store64 (r + 104) ((1 : UInt64) <<< 32)
  Mem.store64 (r + 96) a.lamports
  return true

/-- The stake account at `key` as the turn takes it: none if it is not here; some none if it is not delegated
stake; else its delegation, lamports and the size of its data. -/
def stakeOf (h : UInt64) (key : ByteArray) : IO (Option (Option (Epoch.Delegation × UInt64 × Nat))) := do
  let p ← findStake h key
  if p == notFound then
    return none
  let r := (← Mem.load64 (h + hRecs)) + stakeRecord * p
  let w ← Mem.load64 (r + 104)
  if w >>> 32 != 2 then
    return some none
  let voter := Sys.scratch 32
  Mem.copy (Unsafe.addr voter + 24) (r + 32) 32
  let voter ← Sys.setSize voter 32
  let d : Epoch.Delegation := ⟨voter, ← Mem.load64 (r + 64), ← Mem.load64 (r + 72), ← Mem.load64 (r + 80), ← Mem.load64 (r + 88)⟩
  return some (some (d, ← Mem.load64 (r + 96), (w &&& 0xFFFFFFFF).toNat))

/-- Room in the arena for `n` bytes of data: where they go, or `notFound` if there is no memory for them. -/
def arenaFor (h n : UInt64) : IO UInt64 := do
  let used ← Mem.load64 (h + hUsed)
  let room ← Mem.load64 (h + hRoom)
  if used + n > room then
    let mut grown := 2 * room
    while used + n > grown do
      grown := 2 * grown
    let a ← remapped (← Mem.load64 (h + hArena)) room grown
    if a == 0 then
      return notFound
    Mem.store64 (h + hArena) a
    Mem.store64 (h + hRoom) grown
  Mem.store64 (h + hUsed) (used + n)
  return used

/-- Puts the vote account (or whatever is at an address a delegation names) `a` here, as it is now. False if there is
no memory for it. -/
def putVote (h : UInt64) (a : Sbpf.Account) : IO Bool := do
  let mut p ← findVote h a.key
  if p == notFound then
    p ← added h hVCount hVCap hVRecs hVTable hVSlots voteRecord a.key
    if p == notFound then
      return false
    let r := (← Mem.load64 (h + hVRecs)) + voteRecord * p
    Mem.store64 (r + 88) 0
  let size := a.data.size.toUInt64
  let r0 := (← Mem.load64 (h + hVRecs)) + voteRecord * p
  if size > (← Mem.load64 (r0 + 88)) then
    let at_ ← arenaFor h size
    if at_ == notFound then
      return false
    Mem.store64 (r0 + 72) at_
    Mem.store64 (r0 + 88) size
  -- (the arena may have moved; the record has not)
  let arena ← Mem.load64 (h + hArena)
  Mem.copy (r0 + 32) (Unsafe.addr a.owner + 24) 32
  Mem.store64 (r0 + 64) a.lamports
  Mem.store64 (r0 + 80) size
  Mem.store64 (r0 + 96) (if a.executable then 1 else 0)
  Mem.copy (arena + (← Mem.load64 (r0 + 72))) (Unsafe.addr a.data + 24) size
  return true

/-- `n` bytes at `p`, as an array. -/
def bytesAt (p : UInt64) (n : Nat) : IO ByteArray := do
  let b := Sys.scratch n
  Mem.copy (Unsafe.addr b + 24) p n.toUInt64
  Sys.setSize b n.toUInt64

/-- The account at `key` as it is here, if it is. -/
def voteOf (h : UInt64) (key : ByteArray) : IO (Option Sbpf.Account) := do
  let p ← findVote h key
  if p == notFound then
    return none
  let r := (← Mem.load64 (h + hVRecs)) + voteRecord * p
  let owner ← bytesAt (r + 32) 32
  let size ← Mem.load64 (r + 80)
  let data ← bytesAt ((← Mem.load64 (h + hArena)) + (← Mem.load64 (r + 72))) size.toNat
  return some ⟨key, owner, ← Mem.load64 (r + 64), data, (← Mem.load64 (r + 96)) == 1⟩

/-- Takes in `a`, an account a block made final changed: here if it was here already, or is owned by the stake or
the vote program. False if there was no memory for it. -/
def changed (h : UInt64) (a : Sbpf.Account) : IO Bool := do
  let mut ok := true
  if a.owner == stakeProgram || (← findStake h a.key) != notFound then
    ok ← putStake h a
    bump h cSettled
  if a.owner == voteProgram || (← findVote h a.key) != notFound then
    ok := (← putVote h a) && ok
    bump h cVSettled
  return ok

/-- Takes in what a block made final changed: of `accounts`, those marked 1 in `unsaved` (the others it only read,
as the final world has them; of those, vote accounts not here yet are put here). False if there was no memory for one: it is then dropped (`drop`). -/
def settle (h : UInt64) (accounts : Array Sbpf.Account) (unsaved : Array UInt64) : IO Bool := do
  if !(← on h) then
    return true
  let mut ok := true
  for hk : k in [0:accounts.size] do
    let a := accounts[k]'hk.upper
    if (if h2 : k < unsaved.size then unsaved[k] else 0) == 1 then
      ok := (← changed h a) && ok
    else if a.owner == voteProgram && (← findVote h a.key) == notFound then
      -- (a vote account only read, not here yet, as one a delegation names now may be: as the world has it)
      ok := (← putVote h a) && ok
  if !ok then
    drop h
  return ok

end StakesCache
