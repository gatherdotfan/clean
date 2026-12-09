import Solana.Accounts
import Crypto.Sha256

/-! A log of changes reopened to be filled again (`Accounts.Shard.reopen` with `filling`, as `replay --live` reopens
STATE/live's when it goes on from a saved state) is cut back to the length bank.bin counts first: what lies after
it, a save that was killed after writing to the log but before its bank.bin, is no state. The log is written at its
end (O_APPEND), so one that could not be cut would take the next records after those bytes while its index points
where it was cut, to them.

Here a log takes a record of address `a` and is counted to there (as bank.bin would count it), then a newer record of
`a` (the unfinished save), and is reopened to be filled at the length counted. Then it takes a record of `c`, and is
reopened again at its new length, as the restart after would. Each time `a` must read as the record counted and `c`
as written. Where the cut fails (tests/reopen_cut.sh runs this with every ftruncate failing), the reopen must fail.

(Runs as machine code only: it uses files.) -/

open Accounts

def base : String := "build/tests/reopen-cut"

def owner : ByteArray := Sha256.hash "owner".toUTF8

def addr (s : String) : ByteArray := Sha256.hash s.toUTF8

def recordOf (key : ByteArray) (v : UInt64) : ByteArray :=
  recordFrom (key ++ owner) 0 32 (v + 1) noRent v false (Sha256.hash (key ++ Wire.putU64 ByteArray.empty v)) 0 32

/-- Writes `r` to the log `s` (its pending bytes `p`). -/
def put (s : Shard) (p : ByteArray) (r : ByteArray) : IO (Shard × ByteArray) := do
  let (entry, loc) ← s.locate p r 0
  let s2 ← s.point entry (loc == none_) (Shard.keyOf r 0) (s.flushed + p.size.toUInt64)
  return (s2, p ++ r)

/-- What the log `s` reads for `a` and `c`. -/
def reads (s : Shard) (a c : ByteArray) (cWritten : Bool) : IO String := do
  let (_, _, ra) ← s.find ByteArray.empty a
  let (_, _, rc) ← s.find ByteArray.empty c
  let aSays := if ra == recordOf a 1 then "the record counted" else if ra == recordOf a 2 then "THE RECORD OF THE UNFINISHED SAVE" else "NOT A RECORD WRITTEN"
  let cSays := if !cWritten then (if rc.size == 0 then "none" else "A RECORD") else if rc == recordOf c 3 then "as written" else "NOT AS WRITTEN"
  return s!"a: {aSays}; c: {cSays}"

def main : IO Unit := do
  Sys.mkdir "build"
  Sys.mkdir "build/tests"
  Sys.mkdir base
  let a := addr "a"
  let c := addr "c"
  let s0 ← Shard.create base 0 7
  let (s1, p1) ← put s0 ByteArray.empty (recordOf a 1)
  let s2 ← s1.flush p1
  let counted := s2.flushed
  let (s3, p3) ← put s2 ByteArray.empty (recordOf a 2)
  let s4 ← s3.flush p3
  Sys.close s4.fd
  IO.println s!"written: {s4.flushed} bytes, {counted} of them counted"
  let r ← Shard.reopen base 0 7 counted true
  if r.failed then
    IO.println "reopened to be filled: FAILED (the log could not be cut back)"
    return
  IO.println s!"reopened to be filled: {← Sys.fileSize r.fd} bytes; {← reads r a c false}"
  let (r1, q1) ← put r ByteArray.empty (recordOf c 3)
  let r2 ← r1.flush q1
  IO.println s!"after a record of c: {← reads r2 a c true}"
  Sys.close r2.fd
  let again ← Shard.reopen base 0 7 r2.flushed false
  if again.failed then
    IO.println "reopened again: FAILED"
    return
  IO.println s!"reopened again at {r2.flushed} bytes: {← reads again a c true}"
