import Solana.Snapshot
import Solana.Resume

/-! An epoch's stakes as a file (`Snapshot.EpochStakes.toBytes`, `ofBytes`) with validators that lack a BLS key or
a fee collector.

A snapshot's epoch stakes list every staked vote account, also one with no BLS key (its vote account has none)
and one of an older layout, with no collector: both are empty in its `Voter`. Every record of the file is
160 bytes, read at fixed places, so such a validator must take its 160 bytes too: written as it is, an empty key
would shift every record after it by 48 bytes, and the file would read as other validators, other stakes and
other keys (or be refused as not whole 160-byte records). Each voter must come back as it went in, the file
must be whole records whose stakes add up to its total (`Resume.stakesOf`), and a file written before (whose
validators all had both) must read as it did. -/

def filled (n : Nat) (first fill : UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for i in [0:n] do
    b := b.push (if i == 0 then first else fill)
  return b

def voter (k : Nat) (bls collector : Bool) : Snapshot.Voter :=
  ⟨filled 32 k.toUInt8 1, filled 32 k.toUInt8 2, 1000000 * (k + 1).toUInt64, if bls then filled 48 k.toUInt8 7 else ByteArray.empty,
    if collector then filled 32 k.toUInt8 3 else ByteArray.empty, 100 * k.toUInt64⟩

def same (a b : Snapshot.Voter) : Bool :=
  a.vote == b.vote && a.node == b.node && a.stake == b.stake && a.bls == b.bls && a.collector == b.collector && a.commission == b.commission

def main : IO Unit := do
  let voters := #[voter 0 true true, voter 1 false true, voter 2 true false, voter 3 false false, voter 4 true true]
  let mut total : UInt64 := 0
  for v in voters do
    total := total + v.stake
  let e : Snapshot.EpochStakes := ⟨12, total, voters⟩
  let file := e.toBytes
  IO.println s!"{voters.size} validators (one without a BLS key, one without a collector, one without either): {file.size} bytes"
  let (wrong, there) := Resume.stakesOf 12 0 file 100000
  IO.println s!"as stakes-12.bin: {if wrong != "" then s!"REFUSED: {wrong}" else if there then "whole" else "none"}"
  let back := Snapshot.EpochStakes.ofBytes file
  IO.println s!"read back: epoch {back.epoch}, total {back.total}, {back.voters.size} validators"
  for h : k in [0:voters.size] do
    let v := voters[k]
    let w := if h2 : k < back.voters.size then back.voters[k] else voter 99 false false
    IO.println s!"  validator {k}: {if same v w then "as written" else "DIFFERS"} (stake {w.stake}, commission {w.commission}, BLS key {w.bls.size} bytes, collector {w.collector.size} bytes)"
  -- a file as written before validators could lack either: every record a key and a collector, the commission alone
  let mut old := Wire.putU64 (Wire.putU64 ByteArray.empty 12) 3000000
  for k in [0:2] do
    let v := voter k true true
    old := Wire.putU64 (Wire.putU64 ((old ++ v.vote) ++ v.node) v.stake) v.commission ++ v.bls ++ v.collector
  let before := Snapshot.EpochStakes.ofBytes old
  let mut alike := before.voters.size == 2
  for h : k in [0:before.voters.size] do
    alike := alike && same before.voters[k] (voter k true true)
  IO.println s!"a file of before: {if alike then "reads as written" else "DIFFERS"}; written again, the same bytes: {before.toBytes == old}"
