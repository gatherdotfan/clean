import Solana.Accounts
import Crypto.Sha256
import RunReplay

/-! The account cache gives what the store would (`AccountCache`, `RunReplay.World.stored`).

First the cache's tables alone, against a plain list: addresses chosen to collide (whole groups share every byte
the tables look at, their part, their slot and their tag, and differ only in their first eight bytes), put in,
replaced, let go in every order, the tables growing; every address must then be found as the list has it. Then
the bound: filled far past it, the clock lets go until the bytes are within it, and what stays is still right.

Then the cache in replay's world, three times over the same history: with no cache, with one so small it lets go
of accounts all the time, and with a large one, the last two checking every account the cache gives against the
store and every lattice hash put in (`--account-cache-check`). A snapshot store holds some accounts; blocks read
accounts and change them (closing some, making others where there were none), are settled as final, and every few
blocks what they changed is saved, and every other save the accounts held are let go (as a save does once there
are many), so that later blocks find them in the cache or the store. Every account read must be the same in the
three worlds (a digest of all of them is compared), what each says an account adds to the lattice hash must be its
own or not known, and the three logs of changes the saves wrote must be the same bytes.

Then the accounts held across saves: a save marks them used, or puts them back (`RunReplay.remember`), so they
stay while others come and go; without that, they would be let go first.

Then memory: the default bound for what is available, and a cache letting go of what is missing below the floor
(`AccountCache.Cache.fitTo`); and a cache trimmed in parts, as a save in slices trims it (`trimPart`), letting go of
what one trimmed at once does.

Last, two ways a run must stop rather than read an account older than it is: a save whose log of changes cannot be
written (the cache then holds an account the store was to change), and a cache that does not hold what the store
does, caught by the check.
(Runs as machine code only: it uses files and system calls.) -/

open RunReplay

def base : String := "build/tests/account-cache"

def owner : ByteArray := Sha256.hash "owner".toUTF8

/-- Address `i`: in groups of four, all but the first eight bytes the same (one part, one slot, one tag). -/
def address (i : Nat) : ByteArray :=
  let h := Sha256.hash (s!"account {i}").toUTF8
  let g := Sha256.hash (s!"group {i / 4}").toUTF8
  h.extract 0 8 ++ g.extract 8 32

/-- A small generator of numbers (xorshift). -/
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

def accountOf (key : ByteArray) (seed : UInt64) : Sbpf.Account :=
  ⟨key, owner, 1 + seed % 1000000, dataOf seed (seed % 300).toNat, seed % 7 == 0⟩

def recordOf (a : Sbpf.Account) : ByteArray :=
  Accounts.recordFrom (a.key ++ a.owner) 0 32 a.lamports Accounts.noRent 5 a.executable a.data 0 a.data.size

/-- A shard (id 0) in `dir` holding `records`, closed. -/
def fill (dir : String) (records : Array ByteArray) : IO Unit := do
  Sys.mkdir dir
  let mut shard ← Accounts.Shard.create dir 0 7
  let mut pending := ByteArray.empty
  for r in records do
    let (entry, loc) ← shard.locate pending r 0
    shard ← shard.point entry (loc == Accounts.none_) (Accounts.Shard.keyOf r 0) (shard.flushed + pending.size.toUInt64)
    pending := pending ++ r
  let _ ← shard.close pending dir 0

/-- The account `c` gives for `key`'s lamports, or 0 if it has none. -/
def lamportsIn (c : AccountCache.Cache) (key : ByteArray) : UInt64 :=
  match c.get key with
  | some a => if a.key == key then a.lamports else 0xFFFFFFFFFFFFFFFF
  | none => 0

/-- Whether `c` gives every one of `keys` as `model` has it (0: not there). -/
def agrees (c : AccountCache.Cache) (keys : Array ByteArray) (model : Array UInt64) : Bool := Id.run do
  for h : k in [0:keys.size] do
    let want := if hm : k < model.size then model[k]'hm else 0
    if lamportsIn c (keys[k]'h.upper) != want then
      return false
  return true

def tables : IO Unit := do
  let mut keys : Array ByteArray := Array.emptyWithCapacity 400
  for i in [0:400] do
    keys := keys.push (address i)
  let mut c ← AccountCache.create 0x100000000000 false
  let mut model : Array UInt64 := Array.replicate keys.size 0
  let mut s : UInt64 := 12345
  let mut wrong := 0
  let mut drops := 0
  for step in [0:20000] do
    s := next s
    let k := (s % keys.size.toUInt64).toNat
    let key := if h : k < keys.size then keys[k]'h else ByteArray.empty
    s := next s
    if s % 3 == 0 then
      -- let go of it, if it is there
      let at_ := c.find key
      if at_ != AccountCache.notFound then
        c := c.drop at_
        drops := drops + 1
      if h : k < model.size then
        model := model.set k 0 h
    else
      let v := 1 + s % 1000
      c := c.put ⟨key, owner, v, dataOf s 10, false⟩ ByteArray.empty
      if h : k < model.size then
        model := model.set k v h
    if step % 500 == 0 && !(agrees c keys model) then
      wrong := wrong + 1
  let mut held := 0
  for v in model do
    if v != 0 then
      held := held + 1
  IO.println s!"tables: 20000 puts and drops over {keys.size} addresses in groups of four alike, {drops} let go: {if wrong == 0 && agrees c keys model then "every address found as it should be" else s!"WRONG at {wrong} checks"}; {c.count} held, as the list has {held}"
  -- the bound
  let mut d ← AccountCache.create 40000 false
  for h : k in [0:keys.size] do
    d := d.put (accountOf (keys[k]'h.upper) (k.toUInt64 * 7919 + 1)) ByteArray.empty
    d ← d.trim
  let mut right := true
  let mut found := 0
  for h : k in [0:keys.size] do
    match d.get (keys[k]'h.upper) with
    | some a =>
      found := found + 1
      if !(a.key == keys[k]'h.upper && AccountCache.same a (accountOf (keys[k]'h.upper) (k.toUInt64 * 7919 + 1))) then
        right := false
    | none => pure ()
  IO.println s!"the bound: {keys.size} accounts into 40000 bytes: {if d.bytes <= 40000 then "within it" else s!"OVER IT ({d.bytes})"}, {if found.toUInt64 == d.count && found < keys.size && found > 0 then "some let go, the rest found" else s!"WRONG: {found} found, {d.count} counted"}, {if right then "each as it was put in" else "SOME WRONG"}"

/-- A world over the snapshot in `snap`, writing its changes to a new log in `log`, with `cache`. -/
def world (snap log : String) (cache : AccountCache.Cache) : IO World := do
  let shard ← Accounts.Shard.openRead snap 0 7
  Sys.mkdir log
  let written ← Accounts.Shard.create log 0 7
  return ⟨#[shard], #[written], Held.empty 1024, #[], Held.empty 1024, ByteArray.empty, cache, Held.empty 1⟩

/-- The account at `key` as a block reads it, kept with the block if read from the store (`RunReplay.gather`). -/
def read (w : World) (key : ByteArray) : IO (World × Sbpf.Account) := do
  match w.recent key with
  | some a => return (w, a)
  | none =>
    let a ← w.stored key
    return (w.keep a false, a)

/-- Whether `hash`, what `w` says the account adds to the lattice hash, is right for `a` (or not known). -/
def hashRight (hash : ByteArray) (a : Sbpf.Account) : Bool :=
  hash.size == 0 || hash == LtHash.contribution a.lamports a.data a.executable a.owner a.key

/-- The same history on `w0`: a digest of every account read, how many lattice hashes were wrong, and how many
were known. -/
def history (w0 : World) (keys : Array ByteArray) : IO (World × ByteArray × Nat × Nat) := do
  let mut w := w0
  let mut digest := ByteArray.empty
  let mut s : UInt64 := 777
  let mut wrong := 0
  let mut known := 0
  let mut saves := 0
  for block in [0:240] do
    w := { w with top := Held.empty 1024 }
    -- reads
    for _ in [0:30] do
      s := next s
      let k := (s % keys.size.toUInt64).toNat
      let key := if h : k < keys.size then keys[k]'h else ByteArray.empty
      let (w1, a) ← read w key
      w := w1
      digest := Sha256.hash (digest ++ recordOf a)
    -- changes: some closed, some made where there was none
    for _ in [0:12] do
      s := next s
      let k := (s % keys.size.toUInt64).toNat
      let key := if h : k < keys.size then keys[k]'h else ByteArray.empty
      let (w1, was) ← read w key
      w := w1
      let before := w.hashOf key
      if !(hashRight before was) then
        wrong := wrong + 1
      if before.size != 0 then
        known := known + 1
      s := next s
      let now : Sbpf.Account := if s % 9 == 0 then absent key else accountOf key s
      w := w.keep now true
      -- (what it adds to the lattice hash, noted as the block's end notes it, for most)
      if s % 4 != 0 then
        w := w.noteHash key (LtHash.contribution now.lamports now.data now.executable now.owner now.key)
      digest := Sha256.hash (digest ++ recordOf was)
    -- final: settled; every sixth block saved, every other save letting go of what is held
    w := w.settle w.top
    w := { w with top := Held.empty 1024 }
    if block % 6 == 5 then
      w ← w.save (block.toUInt64 + 10)
      saves := saves + 1
      if saves % 2 == 0 then
        w := { w with held := Held.empty 1024 }
  return (w, digest, wrong, known)

/-- Rounds of a cache of `most` bytes: 40 accounts new to it put in each, the cache trimmed, as at saves; with
`marked`, `remember` first, `held` holding `hot` unchanged since an earlier save. How many of `hot` are left. -/
def heldRounds (w : World) (hot : Array Sbpf.Account) (marked : Bool) (most : UInt64) : IO Nat := do
  let mut c ← AccountCache.create most false
  let mut held := Held.empty 1024
  for a in hot do
    c := c.put a ByteArray.empty
    held := held.keep a false ByteArray.empty
  held := { held with kept := held.accounts.size }
  let mut n := 0
  for _ in [0:30] do
    if marked then
      c ← remember w c held
    for _ in [0:40] do
      n := n + 1
      c := c.put (accountOf (address (1000 + n)) (n.toUInt64 * 104729 + 3)) ByteArray.empty
    c ← c.trim
  let mut left := 0
  for a in hot do
    if (c.get a.key).isSome then
      left := left + 1
  return left

def memory : IO Unit := do
  let gib : UInt64 := 1073741824
  IO.println s!"the default bound: {AccountCache.defaultFor (150 * gib) / 1048576} MB with 150 GiB available, {AccountCache.defaultFor (14 * gib) / 1048576} MB with 14, {AccountCache.defaultFor (6 * gib)} with 6, {AccountCache.defaultFor (400 * gib) / gib} GiB with 400; the floor {AccountCache.floorOf (256 * gib) / gib} GiB of 256, {AccountCache.floorOf (16 * gib) / gib} of 16"
  let mut c ← AccountCache.create 1073741824 false
  for i in [0:400] do
    c := c.put (accountOf (address i) (i.toUInt64 * 7 + 1)) ByteArray.empty
  let before := c.bytes
  let same1 ← c.fitTo (4 * gib) (2 * gib)
  let same2 ← same1.fitTo 0 (2 * gib)
  let squeezed ← same2.fitTo (2 * gib - 50000) (2 * gib)
  let squeezed2 ← squeezed.fitTo (2 * gib - 50000) (2 * gib)
  IO.println s!"memory short: {if same2.bytes == before then "with enough, or not known, nothing let go" else "LET GO WITH ENOUGH"}; 50000 bytes short: {if squeezed.bytes + 50000 <= before && squeezed.bytes + 50000 + 2000 > before then "as much let go" else s!"WRONG ({before} to {squeezed.bytes})"}, and again at the next save; the bound stays {if squeezed2.most == 1073741824 && squeezed2.bytes + 100000 <= before then "as it was" else "CHANGED"}"

/-- A cache filled far past its bound, some of it marked used again, trimmed at once (`trimTo`) and in parts
(`trimPart` with a clock already past: 64 steps of the hand at a time, as a save in slices does): the same let go. -/
def inParts : IO Unit := do
  let mut c ← AccountCache.create 40000 false
  for i in [0:400] do
    c := c.put (accountOf (address i) (i.toUInt64 * 13 + 7)) ByteArray.empty
  c ← c.trim
  for i in [0:400] do
    if i % 3 == 0 then
      c := c.touch (address i)
    else if i % 5 == 0 then
      c := c.put (accountOf (address (500 + i)) (i.toUInt64 * 11 + 3)) ByteArray.empty
  let atOnce ← c.trimTo 20000
  let mut p := c
  let mut steps : UInt64 := 0
  let mut parts := 0
  let mut done := false
  while !done && parts < 1000 do
    let (p2, s2, d2) ← p.trimPart 20000 steps 0
    p := p2
    steps := s2
    done := d2
    parts := parts + 1
  let mut same := atOnce.count == p.count && atOnce.bytes == p.bytes && atOnce.hand == p.hand && atOnce.marks == p.marks
  for i in [0:900] do
    let a := atOnce.get (address i)
    let b := p.get (address i)
    if a.isSome != b.isSome || (match a, b with | some x, some y => !AccountCache.same x y | _, _ => false) then
      same := false
  IO.println s!"trimmed in parts: {if parts > 3 && done then "in many parts" else s!"IN {parts} PARTS"}, {if same && p.bytes <= 20000 then "the same let go as at once, within the bound" else "NOT AS AT ONCE"}"

/-- How many of `keys` (32 bytes each), from the first, `c` holds, if it holds no other of them (else 0). -/
def firstIn (c : AccountCache.Cache) (keys : ByteArray) : Nat := Id.run do
  let mut m := 0
  for k in [0:keys.size / 32] do
    if (c.get (keys.extract (32 * k) (32 * k + 32))).isSome then
      if m == k then
        m := m + 1
      else
        return 0
  return m

def main : IO Unit := do
  Sys.mkdir "build"
  Sys.mkdir "build/tests"
  Sys.mkdir base
  tables
  -- the snapshot: the first 300 of 400 addresses
  let mut keys : Array ByteArray := Array.emptyWithCapacity 400
  let mut records : Array ByteArray := Array.emptyWithCapacity 300
  for i in [0:400] do
    keys := keys.push (address i)
    if i < 300 then
      records := records.push (recordOf (accountOf (address i) (i.toUInt64 * 31 + 5)))
  let snap := s!"{base}/snap"
  fill snap records
  let (offW, offDigest, offWrong, offKnown) ← history (← world snap s!"{snap}-off" AccountCache.off) keys
  let (smallW, smallDigest, smallWrong, _) ← history (← world snap s!"{snap}-small" (← AccountCache.create 30000 true)) keys
  let (bigW, bigDigest, bigWrong, bigKnown) ← history (← world snap s!"{snap}-big" (← AccountCache.create 1073741824 true)) keys
  let offLog ← Sys.readFile (Accounts.Shard.path s!"{snap}-off" "accounts" 0) 0x10000000
  let smallLog ← Sys.readFile (Accounts.Shard.path s!"{snap}-small" "accounts" 0) 0x10000000
  let bigLog ← Sys.readFile (Accounts.Shard.path s!"{snap}-big" "accounts" 0) 0x10000000
  IO.println s!"no cache: {offW.cache.count} cached; a small one: {if smallW.cache.bytes <= 30000 && smallW.cache.count > 0 then "within its bound" else "OVER ITS BOUND"}; a large one: {if bigW.cache.count > 100 then "many cached" else "FEW CACHED"}"
  IO.println s!"accounts read: {if smallDigest == offDigest && bigDigest == offDigest then "the same with every cache" else "DIFFERENT"}; from the cache, each checked against the store: {← smallW.cache.counter AccountCache.cHits} with the small one, {← bigW.cache.counter AccountCache.cHits} with the large one, of {← bigW.cache.counter AccountCache.cLookups} not held"
  IO.println s!"lattice hashes: {if offWrong + smallWrong + bigWrong == 0 then "every one known is right" else s!"{offWrong + smallWrong + bigWrong} WRONG"}; {if bigKnown > offKnown then "the large cache knew more of them than none" else "THE CACHE KNEW NO MORE"}"
  IO.println s!"logs of changes: {if offLog.size > 0 && smallLog == offLog && bigLog == offLog then "the same bytes" else "DIFFERENT"}"
  -- starting warm: the addresses in use, written down and read back, then read into a new world's cache
  let file := hotKeys bigW 1000000
  let keysBack := hotKeysOf file 2000000
  let fresh ← world snap s!"{snap}-warm" (← AccountCache.create 1073741824 true)
  let (warmed, _, _, _) ← warm { fresh with overlays := bigW.overlays } keysBack 4
  let mut same := true
  for k in [0:keysBack.size / 32] do
    let key := keysBack.extract (32 * k) (32 * k + 32)
    match warmed.cache.get key with
    | some a =>
      let s ← warmed.fromStore key
      if !(a.key == key && AccountCache.same a s) then
        same := false
    | none => same := false
  IO.println s!"starting warm: {keysBack.size / 32} addresses written down (of {bigW.held.accounts.size} held and {bigW.cache.count} cached), {if warmed.cache.count.toNat == keysBack.size / 32 && same then "each in the cache as the store has it" else "SOME WRONG"}; {if (hotKeysOf (file.extract 0 20) 2000000).size == 0 && (hotKeysOf ("hotkeys2".toUTF8 ++ file.extract 8 file.size) 2000000).size == 0 then "a file cut short or of another kind gives none" else "A BAD FILE GIVES SOME"}; {if (hotKeysOf file 10) == keysBack.extract 0 320 && (hotKeysOf (file.extract 0 (16 + 320)) 10) == keysBack.extract 0 320 && hotKeysRead 2000000 == 16 + 32 * 2000000 then "of a longer file, only the first as many as asked for, read alone" else "OF A LONGER FILE, NOT THE FIRST"}"
  -- (into a cache with room for few: the first addresses, the most used, as many as fit; made smaller, it keeps the first)
  let few ← world snap s!"{snap}-warm-few" (← AccountCache.create 30000 false)
  let (fewW, _, _, _) ← warm { few with overlays := bigW.overlays } keysBack 4
  let firstFew := firstIn fewW.cache keysBack
  let smaller ← fewW.cache.trimTo (fewW.cache.bytes / 2)
  let firstSmaller := firstIn smaller keysBack
  IO.println s!"starting warm with room for few: {if firstFew > 0 && firstFew.toUInt64 == fewW.cache.count && fewW.cache.bytes <= 30000 then "the first addresses, as many as fit, within the bound" else s!"WRONG ({firstFew} first, {fewW.cache.count} cached, {fewW.cache.bytes} bytes)"}; {if firstSmaller > 0 && firstSmaller.toUInt64 == smaller.count && firstSmaller < firstFew then "made smaller, it keeps the first" else s!"MADE SMALLER, NOT THE FIRST ({firstSmaller} of {smaller.count})"}"
  -- (an address whose record cannot be read, its log a directory: left out, the start goes on)
  let bad := address 950
  fill s!"{snap}-unread" #[recordOf (accountOf bad 5)]
  Sys.unlink (Accounts.Shard.path s!"{snap}-unread" "accounts" 0)
  Sys.mkdir (Accounts.Shard.path s!"{snap}-unread" "accounts" 0)
  let unreadLog ← Accounts.Shard.openRead s!"{snap}-unread" 0 7
  let u ← world snap s!"{snap}-warm-unread" (← AccountCache.create 1073741824 false)
  let (uW, _, _, unread) ← warm { u with overlays := #[unreadLog] } (bad ++ keysBack.extract 0 320) 4
  IO.println s!"starting warm with a record that cannot be read: {if unread == 1 && uW.cache.count == 10 && (uW.cache.get bad).isNone then "it is left out, the ten others in, the start goes on" else s!"WRONG ({unread} not read, {uW.cache.count} cached)"}"
  -- the accounts held across saves
  let mut hot : Array Sbpf.Account := Array.emptyWithCapacity 10
  for i in [0:10] do
    hot := hot.push (accountOf (address (900 + i)) (i.toUInt64 * 17 + 2))
  let hw ← world snap s!"{snap}-hot" AccountCache.off
  let unmarked ← heldRounds hw hot false 80000
  let marked ← heldRounds hw hot true 80000
  IO.println s!"accounts held across saves: {marked} of 10 still cached after 30 saves of 40 others, kept by each save; {if unmarked < 10 then "fewer" else "AS MANY"} unmarked"
  memory
  inParts
  -- a save whose log cannot be written: it stops, rather than let go of what it held and read the cache's older account
  let stale ← Sys.fork
  if stale == 0 then
    let k := if h : 7 < keys.size then keys[7]'h else ByteArray.empty
    let mut w ← world snap s!"{snap}-stale" (← AccountCache.create 1073741824 false)
    let (w1, was) ← read w k
    w := w1.settle w1.top
    w := { w with top := Held.empty 1024 }
    w ← w.save 20
    w := { w with held := Held.empty 1024 }
    -- (the log's file, from here on, only to be read: no write to it can succeed)
    let ro ← Sys.openFile (Accounts.Shard.path s!"{snap}-stale" "accounts" 0) 0
    let log := w.overlays[0]!
    w := { w with overlays := #[{ log with fd := ro }] }
    let now := accountOf k (was.lamports + 1)
    w := w.keep now true
    w := w.settle w.top
    w := { w with top := Held.empty 1024 }
    w ← w.save 21
    w := { w with held := Held.empty 1024 }
    let a ← w.stored k
    IO.println s!"a log of changes not written: NOT STOPPED (read {a.lamports} lamports, changed to {now.lamports})"
    Sys.exit 0
  let (_, staleStatus) ← Sys.waitChild
  if staleStatus != 0 then
    IO.println s!"a log of changes not written: the save stopped, the run with it"
  -- the check: a cache holding what the store does not
  let pid ← Sys.fork
  if pid == 0 then
    let k := if h : 5 < keys.size then keys[5]'h else ByteArray.empty
    let c := (← AccountCache.create 1073741824 true).put ⟨k, owner, 424242, ByteArray.empty, false⟩ ByteArray.empty
    let w ← world snap s!"{snap}-wrong" c
    let a ← w.stored k
    IO.println s!"a cache that differs from the store: NOT CAUGHT ({a.lamports} lamports)"
    Sys.exit 0
  let (_, status) ← Sys.waitChild
  if status != 0 then
    IO.println s!"a cache that differs from the store: caught, the run stopped"
