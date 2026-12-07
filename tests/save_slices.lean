import Solana.Accounts
import Crypto.Sha256
import RunReplay

/-! A save done in slices (`--save-slices`, `RunReplay.Saving`) saves what a save done at once does, a block reads
what it would meanwhile, and a stop at any moment leaves the save before or the save itself, never a mix.

A snapshot store holds 300 accounts. Block 1 changes some, makes some, reads others; it is saved (slot 10); block
2 does the same over others, closing some and making 30 of 150 KB (more than the 4 MiB a log is written in), and
is saved (slot 20); block 3 changes some just after the save of slot 20 began.

1. The same: the two saves done at once (`World.save`, and the files as `checkpoint` writes them) and in slices of
   every size (1, 2, 3, 7 and 63 positions of what was held, and all at once): the same log, bank.bin, stake-keys.bin
   and processed-SLOT.bin, byte for byte; what is held after; and the same accounts in the cache. Also with a cache so
   small that each save trims it (`AccountCache.Cache.trimPart`, a part at a time in slices): the same cache, entry
   for entry, as the saves at once leave.
2. What a block reads while the save goes on, in every state of it (after each slice): every account as it is,
   whether block 2 changed it just before the save began, block 3 just after, or neither; also where what was
   held is let go at the save's start (as it is once there are many), so that the saved accounts are found only in
   `World.saving`: and without that layer, reads would be wrong, which shows the reads go through it.
3. A stop at any moment (kill -9 of the process saving, at each point: before the first slice, after one of the
   log, after the log, after its fsync, after each file, after bank.bin, in the middle of the cache taking what was
   held, in the middle of the block files going, in the middle of what was held being let go, and done): bank.bin is that of slot 10 or of slot 20, the log is
   cut back to the length it says (`Accounts.Shard.reopen`), and every account reads as that save left it.
4. A log that cannot be written stops the save, with no new bank.bin; and a damaged log is still refused.
5. A save during which the log's index doubles (its log already holding 2,400 other accounts: the save of slot 20
   takes it past five eighths full), the index doubling a part at a time (`Accounts.Shard.grow` with `gradual`, as
   `run` has it): at once and in slices of 1, 7 and all, the same files as where it doubles at once; and a block
   reads every account as it is in every state of the save, among them those where the old table is still asked.

(Runs as machine code only: it uses files, processes and system calls.) -/

open RunReplay

def base : String := "build/tests/save-slices"

def owner : ByteArray := Sha256.hash "owner".toUTF8

def address (i : Nat) : ByteArray := Sha256.hash (s!"saved {i}").toUTF8

def next (s : UInt64) : UInt64 :=
  let a := s ^^^ (s <<< 13)
  let b := a ^^^ (a >>> 7)
  b ^^^ (b <<< 17)

def dataOf (seed : UInt64) (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  let mut s := seed
  for k in [0:n] do
    s := next s
    b := b.push (if k % 3 == 0 then 0 else s.toUInt8)
  return b

/-- Account `i` as version `v` leaves it: closed (no lamports) for every 13th of a version past 1. -/
def accountOf (i : Nat) (v : UInt64) : Sbpf.Account :=
  let seed := next (i.toUInt64 * 1000003 + v * 7919 + 1)
  if v > 1 && i % 13 == 0 then ⟨address i, Sbpf.systemProgram, 0, ByteArray.empty, false⟩
  else ⟨address i, owner, 1 + seed % 1000000, dataOf seed (if i >= 400 then 150000 else (seed % 300).toNat), seed % 7 == 0⟩

def absentAt (i : Nat) : Sbpf.Account := ⟨address i, Sbpf.systemProgram, 0, ByteArray.empty, false⟩

def keyCount : Nat := 430

/-- Two accounts are the same as a block sees them (one with no lamports is none). -/
def same (a b : Sbpf.Account) : Bool :=
  a.key == b.key && ((a.lamports == 0 && b.lamports == 0) ||
    (a.lamports == b.lamports && a.data == b.data && a.owner == b.owner && a.executable == b.executable))

def recordOf (a : Sbpf.Account) : ByteArray :=
  Accounts.recordFrom (a.key ++ a.owner) 0 32 a.lamports Accounts.noRent 5 a.executable a.data 0 a.data.size

/-- The snapshot's store: accounts 0 to 299 as version 0. -/
def fillSnapshot (dir : String) : IO Unit := do
  Sys.mkdir dir
  let mut shard ← Accounts.Shard.create dir 0 7
  let mut pending := ByteArray.empty
  for i in [0:300] do
    let r := recordOf (accountOf i 0)
    let (entry, loc) ← shard.locate pending r 0
    shard ← shard.point entry (loc == Accounts.none_) (Accounts.Shard.keyOf r 0) (shard.flushed + pending.size.toUInt64)
    pending := pending ++ r
  let _ ← shard.close pending dir 0

def model0 : Array Sbpf.Account := Id.run do
  let mut m : Array Sbpf.Account := Array.emptyWithCapacity keyCount
  for i in [0:keyCount] do
    m := m.push (if i < 300 then accountOf i 0 else absentAt i)
  return m

/-- A block of version `v`: reads `reads`, changes `changes` (as `step` keeps them), and is made final (`settle`).
Returns the world and the model after. -/
def block (w0 : World) (m0 : Array Sbpf.Account) (v : UInt64) (changes reads : Array Nat) : IO (World × Array Sbpf.Account) := do
  let mut w := w0
  let mut m := m0
  for i in reads do
    let (w2, _) ← w.fetch (address i)
    w := w2
  for i in changes do
    let a := accountOf i v
    w := w.keep a true
    m := m.set! i a
  w := { w.settle w.top with top := Held.empty 1024 }
  return (w, m)

def range (a b : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := Array.emptyWithCapacity (b - a)
  for i in [a:b] do
    out := out.push i
  return out

def cat (a b : Array Nat) : Array Nat := Id.run do
  let mut o := a
  for x in b do
    o := o.push x
  return o

def block1 (w : World) (m : Array Sbpf.Account) : IO (World × Array Sbpf.Account) :=
  block w m 1 (cat (range 0 120) (range 300 320)) (range 200 240)

def block2 (w : World) (m : Array Sbpf.Account) : IO (World × Array Sbpf.Account) :=
  block w m 2 (cat (cat (range 60 180) (range 320 340)) (range 400 430)) (range 240 260)

def block3 (w : World) (m : Array Sbpf.Account) : IO (World × Array Sbpf.Account) :=
  block w m 3 (cat (cat (range 100 110) (range 170 176)) (cat (range 330 335) (range 340 345))) (range 260 265)

def processedOf (slot : UInt64) : Array (Array UInt64) := #[#[slot, 1], #[slot, 2, 3, 4]]

def bankTail (slot : UInt64) : ByteArray := dataOf (slot + 99) 2120

/-- A world over the snapshot in `dir/snap`, its log of changes in `dir/live`, a cache of `most` bytes that checks
what it takes. -/
def worldOf (dir : String) (most : UInt64) : IO World := do
  Sys.mkdir dir
  fillSnapshot s!"{dir}/snap"
  Sys.mkdir s!"{dir}/live"
  let shard ← Accounts.Shard.openRead s!"{dir}/snap" 0 7
  let log ← Accounts.Shard.create s!"{dir}/live" 0 7
  let cache ← AccountCache.create most true
  return ⟨#[shard], #[log], Held.empty 1024, #[], Held.empty 1024, ByteArray.empty, cache, Held.empty 1⟩

def world (dir : String) : IO World := worldOf dir 1073741824

/-- Saves at once, as `checkpoint` does (`World.save`, then the files). -/
def saveAtOnce (w : World) (dir : String) (slot : UInt64) : IO World := do
  let saved ← w.save slot
  let log := saved.overlays[0]!
  let _ ← Sys.sync log.fd
  let _ ← Sys.writeFileDurable s!"{dir}/stake-keys.bin" dir saved.stakeKeys
  let _ ← Sys.writeFileDurable s!"{dir}/processed-{slot}.bin" dir (StatusCache.save (processedOf slot))
  let _ ← Sys.writeFileDurable s!"{dir}/bank.bin" dir (Resume.bankMagic ++ u64 slot ++ u64 log.flushed ++ bankTail slot)
  return saved

/-- Begins a save in slices of `w` as of `slot` (after the save of `from_`); with `letGo`, what is held is let go, as
it is when there is much. -/
def begin (w : World) (dir : String) (slot from_ : UInt64) (letGo : Bool) : IO (Option (Saving × World)) :=
  Saving.beginWith w (!letGo && w.held.staysAfterSave) slot true dir s!"{dir}/blocks" "" from_ w.stakeKeys (processedOf slot)
    (Resume.bankMagic ++ u64 slot) (bankTail slot)

/-- Does a save in slices of `most` positions (0: all at once). -/
def finish (s0 : Saving) (w0 : World) (most : Nat) : IO World := do
  let mut s := s0
  let mut w := w0
  while !s.done do
    let (s2, w2) ← if most == 0 then s.work w 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF else s.work w 0 most
    s := s2
    w := w2
  return w

def saveInSlices (w : World) (dir : String) (slot from_ : UInt64) (most : Nat) : IO World := do
  match ← begin w dir slot from_ false with
  | some (s, w2) => finish s w2 most
  | none =>
    IO.println "NO LOG TO SAVE TO"
    return w

def blockFiles (dir : String) (first last : UInt64) : IO Unit := do
  Sys.mkdir s!"{dir}/live/blocks"
  let mut s := first
  while s <= last do
    let _ ← Sys.writeFileAtomic s!"{dir}/live/blocks/{s}.block" (dataOf s 100)
    s := s + 1

def blocksLeft (dir : String) (first last : UInt64) : IO Nat := do
  let mut n := 0
  let mut s := first
  while s <= last do
    if (← Sys.readFile s!"{dir}/live/blocks/{s}.block" 1000).size != 0 then
      n := n + 1
    s := s + 1
  return n

def fileOf (path : String) : IO ByteArray := Sys.readFile path 0x10000000

/-- A digest of what the cache gives for every address: the lamports and data of each found, or 0. -/
def cacheDigest (c : AccountCache.Cache) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 65536
  for i in [0:keyCount] do
    match c.get (address i) with
    | some a => b := (Wire.putU64 b a.lamports) ++ a.data
    | none => b := Wire.putU64 b 0
  return Sha256.hash b ++ Wire.putU64 ByteArray.empty c.count ++ Wire.putU64 ByteArray.empty c.bytes

def heldDigest (h : Held) : String := Id.run do
  let mut unsaved := 0
  for u in h.unsaved do
    unsaved := unsaved + u.toNat
  return s!"{h.accounts.size} held, {h.kept} kept, {unsaved} unsaved"

/-- How many accounts `w` reads otherwise than `m` has them. -/
def wrongReads (w : World) (m : Array Sbpf.Account) : IO Nat := do
  let mut wrong := 0
  for i in [0:keyCount] do
    if !(same (← w.get (address i)) m[i]!) then
      wrong := wrong + 1
  return wrong

-- ---- 1. the same, at once and in slices

def identity : IO Unit := do
  let dir0 := s!"{base}/at-once"
  let w ← world dir0
  let (w, m) ← block1 w model0
  let w ← saveAtOnce w s!"{dir0}/live" 10
  let (w, _) ← block2 w m
  let ref ← saveAtOnce w s!"{dir0}/live" 20
  let files := #["accounts-00.bin", "bank.bin", "stake-keys.bin", "processed-20.bin"]
  let mut refFiles : Array ByteArray := Array.emptyWithCapacity 4
  for f in files do
    refFiles := refFiles.push (← fileOf s!"{dir0}/live/{f}")
  IO.println s!"at once: the log {refFiles[0]!.size} bytes, bank.bin {refFiles[1]!.size}; {heldDigest ref.held}; {ref.cache.count} in the cache"
  for most in #[1, 2, 3, 7, 63, 0] do
    let dir := s!"{base}/slices-{most}"
    let w ← world dir
    let (w, m) ← block1 w model0
    blockFiles dir 11 20
    let w ← saveInSlices w s!"{dir}/live" 10 0 most
    let (w, _) ← block2 w m
    let w ← saveInSlices w s!"{dir}/live" 20 10 most
    let mut differ := ""
    for h : k in [0:files.size] do
      if (← fileOf s!"{dir}/live/{files[k]'h.upper}") != refFiles[k]! then
        differ := differ ++ " " ++ files[k]'h.upper
    let heldSame := heldDigest w.held == heldDigest ref.held && w.held.accounts.size == ref.held.accounts.size
    let cacheSame := cacheDigest w.cache == cacheDigest ref.cache
    IO.println s!"in slices of {if most == 0 then "all" else toString most}: {if differ == "" then "the same log, bank.bin, stake-keys.bin and processed-20.bin" else s!"DIFFERENT: {differ}"}; {if heldSame then "the same held" else s!"A DIFFERENT HELD ({heldDigest w.held})"}; {if cacheSame then "the same cache" else "A DIFFERENT CACHE"}; {if w.saving.accounts.size == 0 then "nothing left saving" else "SAVING LEFT"}; {← blocksLeft dir 11 20} block files left"
  -- (with a cache so small that each save trims it: trimmed in slices, it lets go of what it does at once)
  let small : UInt64 := 300000
  let dirS := s!"{base}/small-at-once"
  let w ← worldOf dirS small
  let (w, m) ← block1 w model0
  let w ← saveAtOnce w s!"{dirS}/live" 10
  let (w, _) ← block2 w m
  let refS ← saveAtOnce w s!"{dirS}/live" 20
  let evicted ← refS.cache.counter AccountCache.cEvicted
  for most in #[1, 7, 0] do
    let dir := s!"{base}/small-slices-{most}"
    let w ← worldOf dir small
    let (w, m) ← block1 w model0
    let w ← saveInSlices w s!"{dir}/live" 10 0 most
    let (w, _) ← block2 w m
    let w ← saveInSlices w s!"{dir}/live" 20 10 most
    let sameCache := cacheDigest w.cache == cacheDigest refS.cache && w.cache.hand == refS.cache.hand && w.cache.marks == refS.cache.marks
    IO.println s!"a cache of {small} bytes, in slices of {if most == 0 then "all" else toString most}: {if sameCache then "the same cache as at once" else "A DIFFERENT CACHE"}, {if evicted > 0 && w.cache.bytes <= small then "trimmed within its bound" else s!"NOT TRIMMED ({evicted} let go, {w.cache.bytes} bytes)"}"

-- ---- 2. what blocks read while the save goes on

def reads (what : String) (reset : Bool) : IO Unit := do
  let dir := s!"{base}/reads-{what}"
  let w ← world dir
  let (w, m) ← block1 w model0
  let w ← saveInSlices w s!"{dir}/live" 10 0 0
  let (w, m) ← block2 w m
  match ← begin w s!"{dir}/live" 20 10 reset with
  | none => IO.println "NO LOG TO SAVE TO"
  | some (s0, w) =>
    let before ← wrongReads w m
    -- (block 3 is made final a slice in: what is held is first copied, as before any block is)
    let (s1, w) ← s0.work w 0 5
    let mid ← wrongReads w m
    let (s1, w) ← s1.beforeSettle w
    let (w, m) ← block3 w m
    let mut s := s1
    let mut w := w
    let mut states := 0
    let mut wrong := before + mid
    let mut viaLayer := 0
    let mut withoutLayer := 0
    while !s.done do
      let (s2, w2) ← s.work w 0 5
      s := s2
      w := w2
      states := states + 1
      wrong := wrong + (← wrongReads w m)
      if !s.done then
        -- (the accounts found in the layer alone, and what reading without it would give)
        for i in [0:keyCount] do
          if w.held.find (address i) == Sbpf.notFound && w.saving.find (address i) != Sbpf.notFound then
            viaLayer := viaLayer + 1
        withoutLayer := withoutLayer + (← wrongReads { w with saving := Held.empty 1, cache := AccountCache.off } m)
    IO.println s!"reads, {what}: {keyCount} accounts read in each of {states} states of the save: {if wrong == 0 then "every one as it is" else s!"{wrong} WRONG"}; {if viaLayer > 0 then "some found only in what was held when the save began" else "none found only in what was held"}{if reset then (if withoutLayer > 0 then ", which without it would read wrong" else ", WHICH WITHOUT IT READ RIGHT TOO") else ""}"

-- ---- 3. a stop at any moment

/-- Where to stop: before the first slice (step 0 at 0) or the first time the save is at `step` with `at_` past `past`. -/
structure Point where
  name : String
  step : Nat
  past : Nat

def points : Array Point := #[
  ⟨"before any slice", 0, 0⟩, ⟨"after a slice of the log", 0, 1⟩, ⟨"after the log, before its fsync", 1, 0⟩,
  ⟨"after the fsync", 2, 0⟩, ⟨"after stake-keys.bin", 3, 0⟩, ⟨"after processed-20.bin", 4, 0⟩, ⟨"after bank.bin", 5, 0⟩,
  ⟨"while the cache takes what was held", 5, 1⟩, ⟨"while the block files go", 6, 0⟩,
  ⟨"while what was held is let go", 6, 1⟩, ⟨"done", 7, 0⟩]

/-- Whether save `s` has come to point `p` (at step 6, `past` 0 is once a block file is gone, 1 once some of what was
held is let go). -/
def reached (s : Saving) (p : Point) : Bool :=
  s.step > p.step || (s.step == p.step &&
    (if p.step == 6 then (if p.past == 0 then s.next > 11 else s.held.accounts.size < s.count) else s.at_ >= p.past))

/-- Each account as the store in `dir` has it once reopened as bank.bin says (the log cut back to its length). -/
def reopened (dir : String) : IO (UInt64 × UInt64 × Bool × Array Sbpf.Account) := do
  let bank ← fileOf s!"{dir}/live/bank.bin"
  let slot := Wire.u64 bank 8
  let length := Wire.u64 bank 16
  let log ← Accounts.Shard.reopen s!"{dir}/live" 0 7 length true
  let shard ← Accounts.Shard.openRead s!"{dir}/snap" 0 7
  let store : World := ⟨#[shard], #[log], Held.empty 1024, #[], Held.empty 1024, ByteArray.empty, AccountCache.off, Held.empty 1⟩
  let mut out : Array Sbpf.Account := Array.emptyWithCapacity keyCount
  for i in [0:keyCount] do
    out := out.push (← store.fromStore (address i))
  let (_, size) ← Sys.sizeOrWhy (Accounts.Shard.path s!"{dir}/live" "accounts" 0)
  let files := (← fileOf s!"{dir}/live/processed-{slot}.bin").size != 0 && (← Sys.sizeOrWhy s!"{dir}/live/stake-keys.bin").1 == 0
  return (slot, if log.failed then 0 else size, files, out)

def stops : IO Unit := do
  for h : k in [0:points.size] do
    let p := points[k]'h.upper
    let dir := s!"{base}/stop-{k}"
    let w ← world dir
    let (w, m1) ← block1 w model0
    blockFiles dir 11 20
    let w ← saveInSlices w s!"{dir}/live" 10 0 0
    let (w, m2) ← block2 w m1
    let pid ← Sys.fork
    if pid == 0 then
      match ← begin w s!"{dir}/live" 20 10 false with
      | none => IO.println "NO LOG TO SAVE TO"
      | some (s0, w0) =>
        let mut s := s0
        let mut w := w0
        repeat
          if reached s p then
            Sys.kill (← Sys.getpid) 9
          let (s2, w2) ← s.work w 0 7
          s := s2
          w := w2
      Sys.exit 0
    let (_, status) ← Sys.waitChild
    let (slot, size, files, accounts) ← reopened dir
    let bank ← fileOf s!"{dir}/live/bank.bin"
    let want := if slot == 20 then m2 else m1
    let mut wrong := 0
    for i in [0:keyCount] do
      if !(same accounts[i]! want[i]!) then
        wrong := wrong + 1
    IO.println s!"stopped {p.name}: {if status &&& 0x7F == 9 then "killed" else s!"NOT KILLED ({status})"}; bank.bin of slot {slot}, the log cut back to its {if size == Wire.u64 bank 16 then "length" else s!"length NOT ({size} for {Wire.u64 bank 16})"}, {if files then "its files there" else "ITS FILES MISSING"}; {if wrong == 0 then s!"every account as the save of slot {slot} left it" else s!"{wrong} ACCOUNTS WRONG"}; {← blocksLeft dir 11 20} block files left"

-- ---- 4. a log that cannot be written, and a damaged one

def failures : IO Unit := do
  let dir := s!"{base}/unwritable"
  let w ← world dir
  let (w, m1) ← block1 w model0
  let w ← saveInSlices w s!"{dir}/live" 10 0 0
  let (w, _) ← block2 w m1
  let length := Wire.u64 (← fileOf s!"{dir}/live/bank.bin") 16
  -- (the log opened to be read only: every write to it fails)
  let readOnly ← Accounts.Shard.reopen s!"{dir}/live" 0 7 length false
  let pid ← Sys.fork
  if pid == 0 then
    match ← begin (w.withLog readOnly) s!"{dir}/live" 20 10 false with
    | none => IO.println "NO LOG TO SAVE TO"
    | some (s, w2) =>
      let _ ← finish s w2 7
      IO.println "a log that cannot be written: SAVED"
    Sys.exit 0
  let (_, status) ← Sys.waitChild
  let bank ← fileOf s!"{dir}/live/bank.bin"
  IO.println s!"a log that cannot be written: {if status &&& 0x7F == 0 && status >>> 8 == 1 then "the save stops the run" else s!"NOT STOPPED ({status})"}, bank.bin still of slot {Wire.u64 bank 8}"
  -- a header within the length bank.bin says, damaged to say more data than any record holds: refused
  let fd ← Sys.openFile (Accounts.Shard.path s!"{dir}/live" "accounts" 0) 1
  let word := ((((ByteArray.emptyWithCapacity 8).push 0xFF).push 0xFF).push 0xFF).push 0xFF ++ dataOf 5 4
  let _ ← Sys.syscall 18 fd (Unsafe.addr word + 24) 8 80 0 0
  Sys.close fd
  let damaged ← Accounts.Shard.reopen s!"{dir}/live" 0 7 length true
  IO.println s!"a damaged log: {if damaged.failed then "refused" else "NOT REFUSED"}"

-- ---- 5. a save during which the log's index doubles

def filler (i : Nat) : Sbpf.Account := ⟨Sha256.hash (s!"filler {i}").toUTF8, owner, 1000 + i.toUInt64, dataOf i.toUInt64 40, false⟩

/-- A world as `world`, its log holding 2,400 other accounts already; its index doubles a part at a time if
`gradual`. -/
def worldFilled (dir : String) (gradual : Bool) : IO World := do
  let w ← world dir
  let mut log := { w.overlays[0]! with gradual := gradual }
  let mut pending := ByteArray.empty
  for i in [0:2400] do
    let r := recordOf (filler i)
    let (entry, loc) ← log.locate pending r 0
    log ← log.point entry (loc == Accounts.none_) (Accounts.Shard.keyOf r 0) (log.flushed + pending.size.toUInt64)
    pending := pending ++ r
  log ← log.flush pending
  return w.withLog log

/-- How many of every 7th filler `w` reads otherwise than it is. -/
def wrongFillers (w : World) : IO Nat := do
  let mut wrong := 0
  let mut i := 0
  while i < 2400 do
    if !(same (← w.get (filler i).key) (filler i)) then
      wrong := wrong + 1
    i := i + 7
  return wrong

def doubling : IO Unit := do
  let files := #["accounts-00.bin", "bank.bin", "stake-keys.bin", "processed-20.bin"]
  -- (the reference: saved at once, the index doubling at once)
  let dir0 := s!"{base}/doubling-reference"
  let w ← worldFilled dir0 false
  let (w, m) ← block1 w model0
  let w ← saveAtOnce w s!"{dir0}/live" 10
  let bits := w.overlays[0]!.bits
  let (w, _) ← block2 w m
  let ref ← saveAtOnce w s!"{dir0}/live" 20
  IO.println s!"doubling: the save of slot 20 doubles the index ({if ref.overlays[0]!.bits == bits + 1 then "one bit more" else "IT DOES NOT"})"
  let mut refFiles : Array ByteArray := Array.emptyWithCapacity 4
  for f in files do
    refFiles := refFiles.push (← fileOf s!"{dir0}/live/{f}")
  for most in #[1000000, 1, 7, 0] do
    let name := if most == 1000000 then "at once" else if most == 0 then "in slices of all" else s!"in slices of {most}"
    let dir := s!"{base}/doubling-{most}"
    let w ← worldFilled dir true
    let (w, m) ← block1 w model0
    let w ← if most == 1000000 then saveAtOnce w s!"{dir}/live" 10 else saveInSlices w s!"{dir}/live" 10 0 most
    let (w, _) ← block2 w m
    let w ← if most == 1000000 then saveAtOnce w s!"{dir}/live" 20 else saveInSlices w s!"{dir}/live" 20 10 most
    let mut differ := ""
    for h : k in [0:files.size] do
      if (← fileOf s!"{dir}/live/{files[k]'h.upper}") != refFiles[k]! then
        differ := differ ++ " " ++ files[k]'h.upper
    let left := if w.indexGrowing then "the old table still asked after" else "the old table gone after"
    IO.println s!"doubling by parts, {name}: {if differ == "" then "the same log, bank.bin, stake-keys.bin and processed-20.bin" else s!"DIFFERENT: {differ}"}; {left}; {if (← wrongFillers w) == 0 then "the others read as they are" else "OTHERS READ WRONG"}"
  -- (what a block reads in every state of the save)
  let dir := s!"{base}/doubling-reads"
  let w ← worldFilled dir true
  let (w, m) ← block1 w model0
  let w ← saveInSlices w s!"{dir}/live" 10 0 0
  let (w, m) ← block2 w m
  match ← begin w s!"{dir}/live" 20 10 false with
  | none => IO.println "NO LOG TO SAVE TO"
  | some (s0, w) =>
    let (s1, w) ← s0.work w 0 5
    let (s1, w) ← s1.beforeSettle w
    let (w, m) ← block3 w m
    let mut s := s1
    let mut w := w
    let mut states := 0
    let mut growing := 0
    let mut wrong := 0
    while !s.done do
      let (s2, w2) ← s.work w 0 5
      s := s2
      w := w2
      states := states + 1
      if w.indexGrowing then
        growing := growing + 1
      wrong := wrong + (← wrongReads w m) + (← wrongFillers w)
    IO.println s!"doubling by parts, reads: {keyCount} accounts and 343 others read in each of {states} states of the save, {if growing > 0 then "some" else "NONE"} while the old table was still asked: {if wrong == 0 then "every one as it is" else s!"{wrong} WRONG"}"

def main : IO Unit := do
  Sys.mkdir "build"
  Sys.mkdir "build/tests"
  Sys.mkdir base
  identity
  reads "held kept" false
  reads "held let go" true
  stops
  failures
  doubling
