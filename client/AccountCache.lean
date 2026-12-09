import Sys
import Alloc
import Solana.Wire
import Solana.SbpfBase

/-!
# Accounts as the store has them, kept decoded in memory

`leansol replay` reads an account from the store when no block it holds has it (`RunReplay.World.stored`): a few
system calls, a record taken apart, its zeros unpacked. This is a cache in front of that: accounts as the store
has them now, decoded, bounded by the bytes they take, the least used let go first.

It holds only what the store holds. The store changes only when what final blocks changed is written to its log
(`RunReplay.World.save`), and that is where accounts are put in here: every account written, and every account read
from the store since the save before, the store's own as it is after the save. An account written replaces what was
here for its address, so nothing here can be older than the store. Accounts the blocks not yet final changed never
come here: those are found before the cache is asked (`RunReplay.World.recent`).

Entries lie in arrays by position (the account, what it adds to the lattice hash where that is known, a mark), found
by address through 4096 tables, each open-addressed as `RunReplay.heldAt`'s: a slot holds 32 bits of the address
above the position + 1. A table grows alone, so a cache of hundreds of millions of accounts never rehashes them all at
once. What is let go is chosen as a clock does: a hand goes round the positions; one marked used since it last passed
is spared and its mark cleared, one not is let go. An account is marked used at each save where blocks hold it: put
in again if a block read it from the store or changed it since the save before, else (held since an earlier save,
unchanged) only marked (`RunReplay.remember`).

The bound is the bytes counted, which the memory the machine has left can lower for a while: at each save, with less
available than a floor (`floorOf`), the cache lets go of as much as is missing (`Cache.fitMemory`).
-/

namespace AccountCache

def notFound : Nat := 0xFFFFFFFF

/-- Bytes counted for an entry's places: in the arrays (the account, its hash, its mark) and in its table (a slot
of 8 bytes in one at most half full). -/
def places : UInt64 := 48

/-- Bytes the allocator gives an account's own object (its header, four fields and its lamports: 56). -/
def accountObject : UInt64 := 64

/-- How many tables the addresses are spread over. -/
def partCount : Nat := 4096

/-- Each table's first size (it doubles when half full). -/
def partFirst : Nat := 64

/-- The 32 bits of an address its slot keeps (its bytes 24 to 28), above the position + 1. -/
@[inline] def tagOf (key : ByteArray) : UInt64 := Wire.u64 key 24 &&& 0xFFFFFFFF00000000

/-- Which table an address belongs to (from its bytes 16 to 24, which the slot within it takes only mixed). -/
@[inline] def partOf (key : ByteArray) : Nat := ((Wire.u64 key 16 * 0x9E3779B97F4A7C15) >>> 52).toNat

/-- Where in a table of `size` slots an address's search starts (`Sbpf.slotOf`'s mix). -/
@[inline] def homeOf (key : ByteArray) (size : Nat) : UInt64 := Sbpf.slotOf key size

/-- The position of `key` among `accounts` by table `slots`, or `notFound`. -/
def findIn (slots : Array UInt64) (accounts : Array Sbpf.Account) (key : ByteArray) : Nat := Id.run do
  let first := homeOf key slots.size
  let tag := tagOf key
  for hi : i in [0:slots.size] do
    let s := slots[(first + i.toUInt64).toNat % slots.size]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi.upper))
    if s == 0 then
      return notFound
    if s &&& 0xFFFFFFFF00000000 == tag then
      let at_ := (s &&& 0xFFFFFFFF).toNat - 1
      if (if h : at_ < accounts.size then (accounts[at_]'h).key == key else false) then
        return at_
  return notFound

/-- Table `slots` with `key` naming `position` (replacing what it named before, if anything). -/
def linkIn (slots : Array UInt64) (accounts : Array Sbpf.Account) (key : ByteArray) (position : Nat) : Array UInt64 := Id.run do
  let first := homeOf key slots.size
  let tag := tagOf key
  for hi : i in [0:slots.size] do
    let at_ := (first + i.toUInt64).toNat % slots.size
    have : at_ < slots.size := Nat.mod_lt _ (Nat.zero_lt_of_lt hi.upper)
    let s := slots[at_]
    if s == 0 || (s &&& 0xFFFFFFFF00000000 == tag &&
        (if h : (s &&& 0xFFFFFFFF).toNat - 1 < accounts.size then (accounts[(s &&& 0xFFFFFFFF).toNat - 1]'h).key == key else false)) then
      return slots.set at_ (tag ||| (position.toUInt64 + 1))
  return slots

/-- Table `slots` without `key`. The entries after it in its run move back where their search would find them
sooner (a table with no marks of what was taken out, so that a search still stops at the first empty slot). -/
def unlinkIn (slots0 : Array UInt64) (accounts : Array Sbpf.Account) (key : ByteArray) : Array UInt64 := Id.run do
  let size := slots0.size
  if size == 0 then
    return slots0
  let first := homeOf key size
  let tag := tagOf key
  let mut hole := notFound
  for hi : i in [0:size] do
    let at_ := (first + i.toUInt64).toNat % size
    let s := if h : at_ < slots0.size then slots0[at_] else 0
    if s == 0 then
      break
    if s &&& 0xFFFFFFFF00000000 == tag &&
        (if h : (s &&& 0xFFFFFFFF).toNat - 1 < accounts.size then (accounts[(s &&& 0xFFFFFFFF).toNat - 1]'h).key == key else false) then
      hole := at_
      break
  if hole == notFound then
    return slots0
  let mut slots := slots0
  let mut j := hole
  for _ in [0:size] do
    j := (j.toUInt64 + 1).toNat % size
    let s := if h : j < slots.size then slots[j] else 0
    if s == 0 then
      break
    let p := (s &&& 0xFFFFFFFF).toNat - 1
    let home := if h : p < accounts.size then (homeOf (accounts[p]'h).key size).toNat else j
    -- (it moves to the hole if the hole lies on its way from its home to where it is)
    let toHole := (hole.toUInt64 + size.toUInt64 - home.toUInt64) % size.toUInt64
    let toHere := (j.toUInt64 + size.toUInt64 - home.toUInt64) % size.toUInt64
    if toHole < toHere then
      if h : hole < slots.size then
        slots := slots.set hole s h
      hole := j
  if h : hole < slots.size then
    slots := slots.set hole 0 h
  return slots

/-- Table `slots` twice the size, every position it holds linked again. -/
def grown (slots : Array UInt64) (accounts : Array Sbpf.Account) : Array UInt64 := Id.run do
  let mut t : Array UInt64 := Array.replicate (2 * slots.size + partFirst) 0
  for s in slots do
    if s != 0 then
      let p := (s &&& 0xFFFFFFFF).toNat - 1
      if h : p < accounts.size then
        t := linkIn t accounts (accounts[p]'h).key p
  return t

-- -------------------------------------------------------------------- counters
--
-- Kept in raw memory, so that a read of the store, which has the cache only to look in, can count too.

/-- Lookups that reached the store's level (held nowhere in memory above it). -/
def cLookups : UInt64 := 0
/-- of them, found in the cache -/
def cHits : UInt64 := 1
/-- in a log of changes; in the snapshot; in neither -/
def cOverlay : UInt64 := 2
def cSnapshot : UInt64 := 3
def cAbsent : UInt64 := 4
/-- microseconds reading the store (counted with `timed` only) -/
def cStoreUs : UInt64 := 5
/-- nonzero: count `cStoreUs` -/
def cTimed : UInt64 := 6
/-- since the start: entries put in at saves, entries let go -/
def cPut : UInt64 := 7
def cEvicted : UInt64 := 8
/-- since the start: saves at which the machine's memory was short and the cache let go to make room (`fitMemory`) -/
def cSqueezed : UInt64 := 9
/-- with `--store-hints`: blocks in a row whose hints found few accounts to ask for (`hintFew`); kept from block to
block, as the three above -/
def cHintQuiet : UInt64 := 10
def counters : UInt64 := 16

/-- The bytes an entry is counted as: what the allocator gives it (`Alloc.bytesFor`, a block of each array's class),
not the bytes it asked for: so a hash of 2048 bytes is counted 4,160 (a block of 4 KiB, and the 64 bytes before it),
and a token account's 165 bytes of data 192. Its places (`places`), the account (`accountObject`), its address, its
owner (none for an absent account, which has the system program's, one array all share: `RunReplay.absent`), its
data and its hash. A hashed token account is so 4,592 bytes, one without a hash 432, an absent one 176. -/
def costOf (a : Sbpf.Account) (hash : ByteArray) : UInt64 :=
  let owner := if a.lamports == 0 && a.data.size == 0 then 0 else Alloc.bytesFor a.owner.size
  places + accountObject + Alloc.bytesFor a.key.size + owner + Alloc.bytesFor a.data.size + Alloc.bytesFor hash.size

structure Part where
  slots : Array UInt64
  count : UInt64

structure Cache where
  parts : Array Part
  accounts : Array Sbpf.Account
  /-- what each adds to the lattice hash, where known (2048 bytes), else empty -/
  hashes : Array ByteArray
  /-- per position: 0 free, 1 held, 2 used since the hand last passed -/
  marks : ByteArray
  /-- positions free to take -/
  free : Array Nat
  /-- bytes counted (`costOf`), and the most there may be (0: the cache is off) -/
  bytes : UInt64
  most : UInt64
  hand : Nat
  count : UInt64
  /-- the counters' memory (`counters` words; 0: none) -/
  stats : UInt64
  /-- check every hit against the store, and every hash put in (`RunReplay.World.stored`, `RunReplay.World.save`) -/
  check : Bool

/-- An entry no longer there (its position free). -/
def vacant : Sbpf.Account := ⟨ByteArray.empty, ByteArray.empty, 0, ByteArray.empty, false⟩

/-- A cache of at most `most` bytes (0: off, nothing is ever put in), its counters in memory of their own. -/
def create (most : UInt64) (check : Bool) : IO Cache := do
  let stats ← Sys.mapMemory (8 * counters)
  let parts : Array Part := if most == 0 then Array.emptyWithCapacity 0 else Array.replicate partCount (⟨Array.replicate partFirst 0, 0⟩ : Part)
  return ⟨parts, Array.emptyWithCapacity (if most == 0 then 0 else 65536), Array.emptyWithCapacity (if most == 0 then 0 else 65536),
    ByteArray.empty, Array.emptyWithCapacity 0, 0, most, 0, 0, stats, check⟩

/-- An empty cache, off, with no counters (for worlds made in tests). -/
def off : Cache := ⟨Array.emptyWithCapacity 0, Array.emptyWithCapacity 0, Array.emptyWithCapacity 0, ByteArray.empty,
  Array.emptyWithCapacity 0, 0, 0, 0, 0, 0, false⟩

def Cache.on (c : Cache) : Bool := c.most != 0

/-- Where the account at `key` is, or `notFound`. -/
def Cache.find (c : Cache) (key : ByteArray) : Nat :=
  let p := partOf key
  if h : p < c.parts.size then findIn (c.parts[p]'h).slots c.accounts key else notFound

/-- The account at `key` as the store has it, if it is here. -/
def Cache.get (c : Cache) (key : ByteArray) : Option Sbpf.Account :=
  let at_ := c.find key
  if h : at_ < c.accounts.size then some (c.accounts[at_]'h) else none

def same (a b : Sbpf.Account) : Bool :=
  a.lamports == b.lamports && a.executable == b.executable && a.owner == b.owner && a.data == b.data

/-- What account `a` adds to the lattice hash, if the cache holds it as it is and knows that (else empty). -/
def Cache.hashFor (c : Cache) (a : Sbpf.Account) : ByteArray :=
  if c.most == 0 then ByteArray.empty else
  let at_ := c.find a.key
  if h : at_ < c.accounts.size ∧ at_ < c.hashes.size then
    if same (c.accounts[at_]'h.1) a then c.hashes[at_]'h.2 else ByteArray.empty
  else ByteArray.empty

/-- Lets go of the entry at position `at_`. -/
def Cache.drop (c : Cache) (at_ : Nat) : Cache := Id.run do
  let ⟨parts0, accounts0, hashes0, marks0, free0, bytes, most, hand, count, stats, check⟩ := c
  if h : at_ < accounts0.size ∧ at_ < hashes0.size ∧ at_ < marks0.size then
    let a := accounts0[at_]'h.1
    let cost := costOf a (hashes0[at_]'h.2.1)
    let p := partOf a.key
    let mut parts := parts0
    if hp : p < parts.size then
      -- (taken out, so that the table is changed in place: it is in `part` alone)
      let ⟨slots0, n⟩ := parts[p]'hp
      parts := parts.set p ⟨Array.emptyWithCapacity 0, 0⟩ hp
      let slots := unlinkIn slots0 accounts0 a.key
      if hp2 : p < parts.size then
        parts := parts.set p ⟨slots, n - 1⟩ hp2
    return ⟨parts, accounts0.set at_ vacant h.1, hashes0.set at_ ByteArray.empty h.2.1, marks0.set at_ 0 h.2.2, free0.push at_,
      (if bytes >= cost then bytes - cost else 0), most, hand, count - 1, stats, check⟩
  return ⟨parts0, accounts0, hashes0, marks0, free0, bytes, most, hand, count, stats, check⟩

/-- `trimTo`'s work from its step `steps0` on (the hand's steps taken so far), until the bytes are at most `most` or the
clock (`Sys.nowUs`) passes `stopAt` (looked at every 64 steps): the cache, the steps taken in all, and whether it is
done. A save in slices (`RunReplay.Saving`) does it a part at a time; its parts let go of what `trimTo` would. -/
def Cache.trimPart (c0 : Cache) (most : UInt64) (steps0 : UInt64) (stopAt : UInt64) : IO (Cache × UInt64 × Bool) := do
  let mut c := c0
  let mut evicted : UInt64 := 0
  -- (two rounds of the hand clear every mark, so this ends)
  let mut steps : UInt64 := steps0
  let mut done := true
  let mut n : UInt64 := 0
  let limit := 2 * c.marks.size.toUInt64 + 2
  while c.bytes > most && c.count != 0 && steps < limit do
    if n % 64 == 63 && (← Sys.nowUs) >= stopAt then
      done := false
      break
    n := n + 1
    steps := steps + 1
    let at_ := if c.hand < c.marks.size then c.hand else 0
    let next := (at_.toUInt64 + 1).toNat
    let mark := if h : at_ < c.marks.size then (c.marks[at_]'h) else 0
    if mark == 2 then
      let ⟨parts, accounts, hashes, marks, free, bytes, most, _, count, stats, check⟩ := c
      c := ⟨parts, accounts, hashes, (if h : at_ < marks.size then marks.set at_ 1 h else marks), free, bytes, most, next, count, stats, check⟩
    else if mark == 1 then
      c := { c.drop at_ with hand := next }
      evicted := evicted + 1
    else
      c := { c with hand := next }
  if c.stats != 0 && evicted != 0 then
    Mem.store64 (c.stats + 8 * cEvicted) ((← Mem.load64 (c.stats + 8 * cEvicted)) + evicted)
  return (c, steps, done)

/-- Lets go of entries, by the clock, until the bytes are at most `most`. -/
def Cache.trimTo (c : Cache) (most : UInt64) : IO Cache := do
  let (c2, _, _) ← c.trimPart most 0 0xFFFFFFFFFFFFFFFF
  return c2

/-- Lets go of entries, by the clock, until the bytes are within the bound. -/
def Cache.trim (c : Cache) : IO Cache := c.trimTo c.most

/-- Marks the account at `key` used, if it is here (so that the clock spares it once more). -/
def Cache.touch (c : Cache) (key : ByteArray) : Cache := Id.run do
  if c.most == 0 then
    return c
  let at_ := c.find key
  let ⟨parts, accounts, hashes, marks, free, bytes, most, hand, count, stats, check⟩ := c
  return ⟨parts, accounts, hashes, (if h : at_ < marks.size then marks.set at_ 2 h else marks), free, bytes, most, hand, count,
    stats, check⟩

/-- `c` with the account `a` as the store has it now, and what it adds to the lattice hash (2048 bytes, or empty if
not known), marked used; what was here for its address is replaced. Not trimmed (`trim`). -/
def Cache.put (c : Cache) (a : Sbpf.Account) (hash : ByteArray) : Cache := Id.run do
  if c.most == 0 then
    return c
  let ⟨parts0, accounts0, hashes0, marks0, free0, bytes, most, hand, count, stats, check⟩ := c
  let p := partOf a.key
  if hp : p < parts0.size then
    let at_ := findIn (parts0[p]'hp).slots accounts0 a.key
    if h : at_ < accounts0.size ∧ at_ < hashes0.size ∧ at_ < marks0.size then
      -- (here already: replaced)
      let before := costOf (accounts0[at_]'h.1) (hashes0[at_]'h.2.1)
      let after := costOf a hash
      return ⟨parts0, accounts0.set at_ a h.1, hashes0.set at_ hash h.2.1, marks0.set at_ 2 h.2.2, free0,
        (if bytes + after >= before then bytes + after - before else 0), most, hand, count, stats, check⟩
    -- (taken out, so that the table is changed in place: it is in `slots` alone)
    let ⟨slots, n⟩ := parts0[p]'hp
    let mut parts := parts0.set p ⟨Array.emptyWithCapacity 0, 0⟩ hp
    let mut accounts := accounts0
    let mut hashes := hashes0
    let mut marks := marks0
    let mut free := free0
    -- (a free position if there is one, else a new one)
    let mut position := accounts.size
    if hf : 0 < free.size then
      let f := free[free.size - 1]'(by omega)
      if h2 : f < accounts.size ∧ f < hashes.size ∧ f < marks.size then
        position := f
        free := free.pop
        accounts := accounts.set f a h2.1
        hashes := hashes.set f hash h2.2.1
        marks := marks.set f 2 h2.2.2
      else
        free := free.pop
    if position == accounts.size then
      accounts := accounts.push a
      hashes := hashes.push hash
      marks := marks.push 2
    -- (the table kept at most half full)
    let room := if 2 * (n + 1) > slots.size.toUInt64 then grown slots accounts else slots
    if hp2 : p < parts.size then
      parts := parts.set p ⟨linkIn room accounts a.key position, n + 1⟩ hp2
    return ⟨parts, accounts, hashes, marks, free, bytes + costOf a hash, most, hand, count + 1, stats, check⟩
  return ⟨parts0, accounts0, hashes0, marks0, free0, bytes, most, hand, count, stats, check⟩

/-- Adds `v` to counter `k`. -/
def Cache.bump (c : Cache) (k v : UInt64) : IO Unit := do
  if c.stats != 0 then
    Mem.store64 (c.stats + 8 * k) ((← Mem.load64 (c.stats + 8 * k)) + v)

/-- Sets counter `k` to `v`. -/
def Cache.setCounter (c : Cache) (k v : UInt64) : IO Unit := do
  if c.stats != 0 then
    Mem.store64 (c.stats + 8 * k) v

def Cache.counter (c : Cache) (k : UInt64) : IO UInt64 := do
  if c.stats == 0 then
    return 0
  Mem.load64 (c.stats + 8 * k)

/-- Counters `cLookups` to `cStoreUs` back to 0 (per block); `timed` says whether to count `cStoreUs`. -/
def Cache.restart (c : Cache) (timed : Bool) : IO Unit := do
  if c.stats != 0 then
    for k in [0:6] do
      Mem.store64 (c.stats + 8 * k.toUInt64) 0
    Mem.store64 (c.stats + 8 * cTimed) (if timed then 1 else 0)

/-- What the counters say of a block, for the `timing:` lines. -/
def Cache.line (c : Cache) : IO String := do
  let lookups ← c.counter cLookups
  let hits ← c.counter cHits
  let overlay ← c.counter cOverlay
  let snapshot ← c.counter cSnapshot
  let absent ← c.counter cAbsent
  let us ← c.counter cStoreUs
  let squeezed ← c.counter cSqueezed
  return s!"accounts not held {lookups}: from the cache {hits}, from the store {overlay + snapshot + absent} (a log {overlay}, the snapshot {snapshot}, none {absent}) in {us} us; the cache holds {c.count} accounts, {c.bytes / 1048576} MB of {c.most / 1048576}{if squeezed != 0 then s!", made smaller for memory at {squeezed} saves" else ""}"

/-- A line of /proc/meminfo (`name` with its colon), in bytes; 0 if it cannot say. -/
def memField (field : String) : IO UInt64 := do
  let b ← Sys.readFile "/proc/meminfo" 65536
  let name := field.toUTF8
  let mut i := 0
  while i + name.size <= b.size do
    if b.extract i (i + name.size) == name then
      let mut j := i + name.size
      let mut kb : UInt64 := 0
      while j < b.size && (Wire.u8 b j == 32 || (Wire.u8 b j >= 48 && Wire.u8 b j <= 57)) do
        if Wire.u8 b j != 32 && kb < 0x10000000000 then
          kb := kb * 10 + (Wire.u8 b j - 48)
        j := j + 1
      return kb * 1024
    i := i + 1
  return 0

/-- The memory the system says is available (MemAvailable), in bytes; 0 if it cannot say. -/
def memAvailable : IO UInt64 := memField "MemAvailable:"

/-- The machine's memory (MemTotal), in bytes; 0 if it cannot say. -/
def memTotal : IO UInt64 := memField "MemTotal:"

def gib : UInt64 := 1073741824

/-- Memory kept back from the default bound for what the run makes after it is set: the fetchers, the vote
service, the logs' indexes growing, the accounts `held` between saves (up to ~5 GB: `RunReplay.World.full`). -/
def reserve : UInt64 := 8 * gib

/-- The default bound for `available` bytes available at the start: a third of what is left after `reserve`, at most
64 GiB (on a machine of 256 GiB with ~150 free, 47 GiB; on one of 16 GiB with ~14 free, 2 GiB; none on a smaller
one). The rest stays for the workers and for the kernel's cache of the store's pages, which serves what this cache
does not hold. -/
def defaultFor (available : UInt64) : UInt64 :=
  let third := (if available > reserve then available - reserve else 0) / 3
  if third > 64 * gib then 64 * gib else third

def defaultMost : IO UInt64 := do
  return defaultFor (← memAvailable)

/-- The memory available below which the cache lets go (`fitMemory`): a sixteenth of the machine's, at least 2 GiB. -/
def floorOf (total : UInt64) : UInt64 := if total / 16 > 2 * gib then total / 16 else 2 * gib

/-- With `available` bytes available and `floor` the least there should be: the bytes `c` is to come down to, if
memory is short (as much as is missing let go), else none. -/
def Cache.goalFor (c : Cache) (available floor : UInt64) : Option UInt64 :=
  if c.most == 0 || available == 0 || available >= floor then none
  else
    let short := floor - available
    some (if c.bytes > short then c.bytes - short else 0)

/-- With `available` bytes available and `floor` the least there should be: `c`, having let go of as much as is
missing (by the clock), if any is. The bound stays: the cache fills again as memory allows. -/
def Cache.fitTo (c : Cache) (available floor : UInt64) : IO Cache := do
  match c.goalFor available floor with
  | none => return c
  | some goal =>
    c.bump cSqueezed 1
    c.trimTo goal

/-- `goalFor` with what /proc/meminfo says now (at a save), counted (`cSqueezed`) if memory is short: what a save
in slices then trims to (`trimPart`), as `fitMemory` does at once. -/
def Cache.memoryGoal (c : Cache) : IO (Option UInt64) := do
  if c.most == 0 then
    return none
  let goal := c.goalFor (← memAvailable) (floorOf (← memTotal))
  if goal.isSome then
    c.bump cSqueezed 1
  return goal

/-- `fitTo` with what /proc/meminfo says now (at a save). -/
def Cache.fitMemory (c : Cache) : IO Cache := do
  if c.most == 0 then
    return c
  c.fitTo (← memAvailable) (floorOf (← memTotal))

end AccountCache
