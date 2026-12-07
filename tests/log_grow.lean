import Solana.Accounts
import Crypto.Sha256

/-! The index of a log that doubles a part at a time (`Accounts.Shard.grow` with `gradual`, `moveSome`) answers
every lookup as one that doubles at once does.

Two logs take the same 12,000 records, one after another: some 6,800 addresses, many changed again and again, every
30th sharing its first eight bytes with the one before (the index keeps only those: the log tells them apart). The index of one
doubles at once; that of the other a part at a time, a few entries moved after each record (none after some), so
that lookups and new addresses come while its old table is still asked. After every 97 records, and at the end,
`locate` and `find` give the same for every address written and for as many never written: where the record is, and
the record. Then both logs, reopened (`Accounts.Shard.reopen`, which builds the index again), read the same too.

(Runs as machine code only: it uses files.) -/

open Accounts

def base : String := "build/tests/log-grow"

def owner : ByteArray := Sha256.hash "owner".toUTF8

def addr (i : Nat) : ByteArray := Sha256.hash (s!"grow {i}").toUTF8

/-- An address with the first eight bytes of `addr i`, and others after. -/
def twin (i : Nat) : ByteArray := (addr i).extract 0 8 ++ (Sha256.hash (s!"twin {i}").toUTF8).extract 0 24

def next (s : UInt64) : UInt64 :=
  let a := s ^^^ (s <<< 13)
  let b := a ^^^ (a >>> 7)
  b ^^^ (b <<< 17)

def keyOf (i : Nat) : ByteArray := if i % 30 == 29 then twin (i - 1) else addr i

def recordOf (key : ByteArray) (v : UInt64) : ByteArray :=
  let data := Sha256.hash (key ++ Wire.putU64 ByteArray.empty v)
  recordFrom (key ++ owner) 0 32 (v + 1) noRent v false data 0 (v.toNat % 17)

/-- Writes `r` to the log `s` (its pending bytes `p`). -/
def put (s : Shard) (p : ByteArray) (r : ByteArray) : IO (Shard × ByteArray) := do
  let (entry, loc) ← s.locate p r 0
  if entry == 0 then
    IO.println "A LOOKUP COULD NOT READ THE LOG"
    return (s, p)
  let s2 ← s.point entry (loc == none_) (Shard.keyOf r 0) (s.flushed + p.size.toUInt64)
  return (s2, p ++ r)

/-- How many of the addresses `0 .. n` (and as many never written, from 100,000 on) the two logs answer
differently, looking at every `stride`-th. -/
def differences (a b : Shard) (pa pb : ByteArray) (n stride : Nat) : IO Nat := do
  let mut wrong := 0
  let mut i := 0
  while i < n do
    for key in #[keyOf i, addr (100000 + i)] do
      let (ea, la) ← a.locate pa key 0
      let (eb, lb) ← b.locate pb key 0
      let (fa, ma, ra) ← a.find pa key
      let (fb, mb, rb) ← b.find pb key
      if la != lb || (ea == 0) != (eb == 0) || ma != mb || ra != rb || (fa == 0) != (fb == 0) || la != ma then
        wrong := wrong + 1
    i := i + stride
  return wrong

def main : IO Unit := do
  Sys.mkdir "build"
  Sys.mkdir "build/tests"
  Sys.mkdir base
  Sys.mkdir s!"{base}/at-once"
  Sys.mkdir s!"{base}/gradual"
  let mut a ← Shard.create s!"{base}/at-once" 0 7
  let created ← Shard.create s!"{base}/gradual" 0 7
  let mut b := { created with gradual := true }
  let mut pa := ByteArray.empty
  let mut pb := ByteArray.empty
  let mut seed : UInt64 := 12345
  let mut written := 0
  let mut checks := 0
  let mut whileGrowing := 0
  let mut doublings := 0
  let mut wrong := 0
  for n in [0:12000] do
    seed := next seed
    -- (new addresses at first, then more and more changes of ones written before)
    let i := if n < 9000 && seed % 4 != 0 then written else (seed >>> 8).toNat % (written + 1)
    if i == written then
      written := written + 1
    let r := recordOf (keyOf i) n.toUInt64
    let bitsBefore := b.bits
    let (a2, pa2) ← put a pa r
    let (b2, pb2) ← put b pb r
    a := a2
    pa := pa2
    b := b2
    pb := pb2
    if b.bits != bitsBefore then
      doublings := doublings + 1
    -- (a few entries moved after each record, none after some)
    b ← b.moveSome ((seed >>> 20) % 4)
    if pa.size >= 65536 then
      a ← a.flush pa
      b ← b.flush pb
      pa := ByteArray.empty
      pb := ByteArray.empty
    if n % 97 == 96 then
      checks := checks + 1
      if b.old != 0 then
        whileGrowing := whileGrowing + 1
      wrong := wrong + (← differences a b pa pb written 7)
  wrong := wrong + (← differences a b pa pb written 1)
  IO.println s!"{written} addresses in 12,000 records; the index doubled {doublings} times, by parts as by once: {a.bits == b.bits && a.used == b.used}"
  IO.println s!"lookups compared {checks + 1} times, {whileGrowing} of them while the old table was still asked: {if wrong == 0 then "every one the same" else s!"{wrong} DIFFERENT"}"
  a ← a.flush pa
  b ← b.moveAll
  b ← b.flush pb
  IO.println s!"all moved: the old table {if b.old == 0 then "gone" else "STILL THERE"}; {if (← differences a b ByteArray.empty ByteArray.empty written 1) == 0 then "every lookup the same" else "LOOKUPS DIFFERENT"}"
  let ra ← Shard.reopen s!"{base}/at-once" 0 7 a.flushed false
  let rb ← Shard.reopen s!"{base}/gradual" 0 7 b.flushed false
  let reread ← differences ra rb ByteArray.empty ByteArray.empty written 1
  let same ← differences a rb ByteArray.empty ByteArray.empty written 1
  IO.println s!"both reopened: {if ra.failed || rb.failed then "FAILED" else "read"}; {if reread == 0 && same == 0 then "every lookup the same, as before" else s!"{reread} and {same} DIFFERENT"}"
