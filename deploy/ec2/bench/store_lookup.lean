import RunReplay

/-! What reading an account from the store costs, the store's pages in memory, and what it would cost done
otherwise: the lookup alone, on a store of synthetic accounts (`RunReplay.World.fromStore`, `AccountCache`).

    store_lookup [ACCOUNTS [LOOKUPS [DIR]]]      (defaults 2000000 1000000 build/bench-store; from the repository's root)

Writes a shard of ACCOUNTS accounts (random addresses; 165 bytes of data, half of them zeros, as a token
account's) to DIR, then looks up LOOKUPS addresses in a random order, nine in ten of them there, four ways:

- `store`: as replay does today: the index (a file of 16-byte entries, mapped) and one read of the log
  (`pread`, `Accounts.Shard.find`: the address, the header and the data of a record of up to 512 bytes); then the
  record taken apart.
- `mapped`: the same index, but the log mapped too: the address checked and the record copied from memory,
  with no system call.
- `full-key`: an index in this process's memory holding whole addresses (32 bytes) and where each record is,
  so no read of the log to be sure of the address; the record from the mapped log.
- `cache`: the accounts decoded, in an `AccountCache` (a hit costs a lookup and nothing else).

Each way runs twice, the first to bring the pages in; the second is timed, in nanoseconds a lookup. Each way's
accounts are digested: the four digests must be the same. Prints, in the `timing:` style, the time of each, and
the memory of each index: the file's, the full-key index's, and what the cache counts, with what each would come
to for a billion accounts. -/

open RunReplay

def tokenOwner : ByteArray := Base58.decode "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"

def keyOf (i : Nat) : ByteArray := Sha256.hash (Wire.putU64 (ByteArray.emptyWithCapacity 8) (i.toUInt64 + 0x51DE0000000))

def next (s : UInt64) : UInt64 :=
  let a := s ^^^ (s <<< 13)
  let b := a ^^^ (a >>> 7)
  b ^^^ (b <<< 17)

def dataOf (i : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 165
  let mut s := i.toUInt64 * 0x9E3779B97F4A7C15 + 1
  for k in [0:165] do
    s := next s
    b := b.push (if k >= 72 && k < 140 then 0 else s.toUInt8)
  return b

def mix (h v : UInt64) : UInt64 := (h ^^^ v) * 0x100000001B3

def digestOf (h : UInt64) (a : Sbpf.Account) : UInt64 :=
  mix (mix (mix h a.lamports) a.data.size.toUInt64) (Wire.u64 a.data 0)

/-- `len` bytes at address `p` of memory. -/
def bytesAt (p len : UInt64) : IO ByteArray := do
  let buf := Sys.scratch len.toNat
  Mem.move (Unsafe.addr buf + 24) p len
  Sys.setSize buf len

/-- Whether the 32 bytes at address `p` are `key`. -/
def sameKeyAt (p : UInt64) (key : ByteArray) : IO Bool := do
  return (← Mem.load64 p) == Wire.u64 key 0 && (← Mem.load64 (p + 8)) == Wire.u64 key 8
    && (← Mem.load64 (p + 16)) == Wire.u64 key 16 && (← Mem.load64 (p + 24)) == Wire.u64 key 24

/-- The record at `loc` of the log mapped at `log`. -/
def recordIn (log loc : UInt64) : IO ByteArray := do
  let head ← bytesAt (log + loc) 88
  -- (lengths no record the store writes has: not read, as `Accounts.Shard.holds` says)
  if !(Accounts.recLengthsHold head) then
    return ByteArray.empty
  let rest := Accounts.recRest head
  if rest == 0 then
    return head
  return head ++ (← bytesAt (log + loc + 88) rest.toUInt64)

/-- `Accounts.Shard.locate`, the address checked in the mapped log instead of read from it. -/
def locateMapped (s : Accounts.Shard) (log : UInt64) (key : ByteArray) : IO UInt64 := do
  let k := Accounts.Shard.keyOf key 0
  let mask := ((1 : UInt64) <<< s.bits.toUInt64) - 1
  let mut i := Accounts.Shard.home s.seed k s.bits
  repeat
    let entry := s.table + 16 * i
    let e ← Mem.load64 entry
    if e == 0 then
      return Accounts.none_
    if e == k then
      let loc ← Mem.load64 (entry + 8)
      if ← sameKeyAt (log + loc) key then
        return loc
    i := (i + 1) &&& mask
  return Accounts.none_

/-- An index of whole addresses: slots (position + 1), the addresses (32 bytes each), where each record is. -/
structure FullIndex where
  slots : Array UInt64
  keys : ByteArray
  locs : Array UInt64

def FullIndex.find (x : FullIndex) (key : ByteArray) : UInt64 := Id.run do
  let n := x.slots.size
  let mut i := (Sbpf.slotOf key n).toNat
  for _ in [0:n] do
    let s := x.slots[i]!
    if s == 0 then
      return Accounts.none_
    let p := (s - 1).toNat
    if Wire.eqAt x.keys (32 * p) key 0 32 then
      return x.locs[p]!
    i := (i + 1) % n
  return Accounts.none_

def FullIndex.add (x : FullIndex) (key : ByteArray) (loc : UInt64) : FullIndex := Id.run do
  let ⟨slots0, keys, locs⟩ := x
  let n := slots0.size
  let mut slots := slots0
  let mut i := (Sbpf.slotOf key n).toNat
  for _ in [0:n] do
    if slots[i]! == 0 then
      slots := slots.set! i (locs.size.toUInt64 + 1)
      break
    i := (i + 1) % n
  return ⟨slots, keys ++ key, locs.push loc⟩

def cached (c : AccountCache.Cache) (key : ByteArray) : Sbpf.Account :=
  match c.get key with
  | some a => a
  | none => absent key

/-- The account at `key` the `way`th way (see above). -/
def lookup (way : Nat) (w : World) (s : Accounts.Shard) (log : UInt64) (full : FullIndex) (c : AccountCache.Cache)
    (key : ByteArray) : IO Sbpf.Account := do
  if way == 0 then
    return ← w.fromStore key
  if way == 3 then
    return cached c key
  let loc ← if way == 1 then locateMapped s log key else pure (full.find key)
  if loc == Accounts.none_ then
    return absent key
  return ofRecord (← recordIn log loc)

def perAccount (b : UInt64) (count : Nat) : UInt64 := if count == 0 then 0 else b / count.toUInt64

def main : IO Unit := do
  let argc ← Sys.argc
  let count := if argc > 1 then (← Sys.arg 1).toNat! else 2000000
  let lookups := if argc > 2 then (← Sys.arg 2).toNat! else 1000000
  let dir ← if argc > 3 then Sys.arg 3 else pure "build/bench-store"
  Sys.mkdir "build"
  Sys.mkdir dir
  let seed : UInt64 := 0x1234567890ABCDEF
  -- the store
  let t0 ← Sys.nowUs
  let mut shard ← Accounts.Shard.create dir 0 seed
  let mut pending := ByteArray.emptyWithCapacity 4300000
  for i in [0:count] do
    let key := keyOf i
    let data := dataOf i
    let r := Accounts.record (key ++ tokenOwner ++ data) 0 32 (2039280 + i.toUInt64) Accounts.noRent 5 false 64 data.size
    let (entry, loc) ← shard.locate pending r 0
    shard ← shard.point entry (loc == Accounts.none_) (Accounts.Shard.keyOf r 0) (shard.flushed + pending.size.toUInt64)
    pending := pending ++ r
    if pending.size >= 4194304 then
      shard ← shard.flush pending
      pending := ByteArray.emptyWithCapacity 4300000
  let _ ← shard.close pending dir 0
  let s ← Accounts.Shard.openRead dir 0 seed
  let logSize ← Sys.fileSize s.fd
  let log ← Sys.mapFile s.fd logSize
  let indexBytes := (16 : UInt64) <<< s.bits.toUInt64
  IO.println s!"store        {count} accounts, log {logSize / 1048576} MB, index {indexBytes / 1048576} MB, written in {((← Sys.nowUs) - t0) / 1000} ms"
  -- the addresses looked up: nine in ten there
  let mut order : Array ByteArray := Array.emptyWithCapacity lookups
  let mut r : UInt64 := 99
  for _ in [0:lookups] do
    r := next r
    let i := (r % count.toUInt64).toNat
    order := order.push (if r % 10 == 0 then keyOf (count + i) else keyOf i)
  let w : World := ⟨#[s], Array.emptyWithCapacity 0, Held.empty 1024, Array.emptyWithCapacity 0, Held.empty 1024, ByteArray.empty, AccountCache.off⟩
  -- the full-key index and the cache, filled (untimed)
  let mut full : FullIndex := ⟨Array.replicate (count * 8 / 5 + 1024) 0, ByteArray.emptyWithCapacity (32 * count), Array.emptyWithCapacity count⟩
  let mut cache ← AccountCache.create 0xFFFFFFFFFFFF false
  for i in [0:count] do
    let key := keyOf i
    let (_, loc) ← s.locate ByteArray.empty key 0
    full := full.add key loc
    cache := cache.put (← w.fromStore key) ByteArray.empty
  let fullBytes := 8 * full.slots.size.toUInt64 + full.keys.size.toUInt64 + 8 * full.locs.size.toUInt64
  let mut digests : Array UInt64 := Array.emptyWithCapacity 4
  for way in [0:4] do
    let mut took : UInt64 := 0
    let mut d : UInt64 := 0
    for pass in [0:2] do
      d := 0xCBF29CE484222325
      let from_ ← Sys.nowUs
      for key in order do
        let a ← lookup way w s log full cache key
        d := digestOf d a
      if pass == 1 then
        took := (← Sys.nowUs) - from_
    digests := digests.push d
    let name := if way == 0 then "store" else if way == 1 then "mapped" else if way == 2 then "full-key" else "cache"
    IO.println s!"timing: lookup {name}: {took * 1000 / lookups.toUInt64} ns a lookup ({lookups} in {took / 1000} ms)"
  let same := digests.size == 4 && digests[1]! == digests[0]! && digests[2]! == digests[0]! && digests[3]! == digests[0]!
  IO.println s!"accounts     {if same then "the same every way" else "DIFFERENT"}"
  IO.println s!"memory       index file {indexBytes / 1048576} MB ({perAccount indexBytes count} B an account: {perAccount indexBytes count} GB for a billion); full-key index {fullBytes / 1048576} MB ({perAccount fullBytes count} B: {perAccount fullBytes count} GB for a billion); cache {cache.bytes / 1048576} MB counted ({perAccount cache.bytes count} B, data included)"
