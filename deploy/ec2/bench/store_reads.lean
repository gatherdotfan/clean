import Solana.Accounts
import Crypto.Sha256
import Encoding.Hex

/-! The reads of the log an account read from the store makes, done as `RunReplay.World.stored` did
(`Accounts.Shard.locate`, then `recordAt`: three `pread`s) or as it does (`find`: one, a second only for a record
longer than `Accounts.Shard.firstRead`), for counting system calls and instructions (`strace -c`, `perf stat`), not for
timing.

    store_reads WAY [ACCOUNTS [LOOKUPS [DIR]]]     WAY: two (locate, recordAt) or find; keys (the addresses
                                                   made, none looked up) to count the rest; build to write
                                                   the shard again; defaults 200000 1000000 build/bench-store-reads

Writes a shard of ACCOUNTS accounts (nine in ten a token account's 165 bytes of data, one in ten a stake
account's 200; random addresses) unless DIR holds one already, then looks up LOOKUPS addresses in a random order,
nine in ten of them there, and prints a digest of the records, which must be the same both ways. -/

def keyOf (i : Nat) : ByteArray := Sha256.hash (Wire.putU64 (ByteArray.emptyWithCapacity 8) (i.toUInt64 + 0x51DE0000000))

def owner : ByteArray := Sha256.hash "owner".toUTF8

def next (s : UInt64) : UInt64 :=
  let a := s ^^^ (s <<< 13)
  let b := a ^^^ (a >>> 7)
  b ^^^ (b <<< 17)

def dataOf (i : Nat) : ByteArray := Id.run do
  let n := if i % 10 == 0 then 200 else 165
  let mut b := ByteArray.emptyWithCapacity n
  let mut s := i.toUInt64 * 0x9E3779B97F4A7C15 + 1
  for k in [0:n] do
    s := next s
    b := b.push (if k >= 72 && k < 140 then 0 else s.toUInt8)
  return b

/-- `locate`, then `recordAt` where there is a record and the entry is not 0 (as `World.stored` did). -/
def twoReads (s : Accounts.Shard) (key : ByteArray) : IO (UInt64 × UInt64 × ByteArray) := do
  let (entry, loc) ← s.locate ByteArray.empty key 0
  if loc == Accounts.none_ || entry == 0 then
    return (entry, loc, ByteArray.empty)
  return (entry, loc, ← s.recordAt ByteArray.empty loc)

def main : IO Unit := do
  let argc ← Sys.argc
  let way ← if argc > 1 then Sys.arg 1 else pure "find"
  let count := if argc > 2 then (← Sys.arg 2).toNat! else 200000
  let lookups := if argc > 3 then (← Sys.arg 3).toNat! else 1000000
  let dir ← if argc > 4 then Sys.arg 4 else pure "build/bench-store-reads"
  Sys.mkdir "build"
  Sys.mkdir dir
  let seed : UInt64 := 0x1234567890ABCDEF
  if (← Sys.readFile (Accounts.Shard.path dir "index" 0) 16).size == 0 || way == "build" then
    let mut shard ← Accounts.Shard.create dir 0 seed
    let mut pending := ByteArray.emptyWithCapacity 4300000
    for i in [0:count] do
      let data := dataOf i
      let r := Accounts.recordFrom (keyOf i ++ owner) 0 32 (2039280 + i.toUInt64) Accounts.noRent 5 false data 0 data.size
      let (entry, loc) ← shard.locate pending r 0
      shard ← shard.point entry (loc == Accounts.none_) (Accounts.Shard.keyOf r 0) (shard.flushed + pending.size.toUInt64)
      pending := pending ++ r
      if pending.size >= 4194304 then
        shard ← shard.flush pending
        pending := ByteArray.emptyWithCapacity 4300000
    let _ ← shard.close pending dir 0
  let s ← Accounts.Shard.openRead dir 0 seed
  let mut digest := ByteArray.empty
  let mut found := 0
  let mut r : UInt64 := 99
  if way == "two" || way == "find" || way == "keys" then
    for _ in [0:lookups] do
      r := next r
      let i := (r % count.toUInt64).toNat
      let key := if r % 10 == 0 then keyOf (count + i) else keyOf i
      let (entry, loc, rec) ← if way == "find" then s.find ByteArray.empty key
        else if way == "two" then twoReads s key else pure (0, Accounts.none_, ByteArray.empty)
      if loc != Accounts.none_ && entry != 0 && rec.size != 0 then
        found := found + 1
        -- (a digest of a sample of the records)
        if found % 1000 == 0 then
          digest := Sha256.hash (digest ++ rec)
  IO.println s!"{way}: {lookups} lookups, {found} records read, digest {Hex.encode (digest.extract 0 8)}"
