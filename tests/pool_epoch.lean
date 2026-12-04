import Solana.VoteService
import Encoding.Hex

/-! A slot's votes are counted against one epoch's validators (`Pool.vote`): a vote passed an epoch with
another number of validators than the one the slot's votes were first counted against is not counted,
and leaves the Pool as it was, rather than being written past the ranks the slot's tally has. Votes passed
the slot's own epoch count as before. -/

open VoteService

def secretOf (k : Nat) : Array UInt64 := Alpenglow.blsKey (Sha256.hash s!"validator {k}".toUTF8)
def nodeOf (k : Nat) : ByteArray := Sha256.hash s!"node {k}".toUTF8

/-- An epoch's validators as the executor writes them: vote account, identity, BLS key, stake. -/
def file (ks : Array Nat) (stakes : Array UInt64) (keys : Array ByteArray) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for h : i in [0:ks.size] do
    let k := ks[i]
    b := Wire.putU64 (b ++ Sha256.hash s!"vote {k}".toUTF8 ++ nodeOf k ++ keys[k]!) stakes[i]!
  return b

def vote (signer : Nat) (kind : UInt8) (slot : UInt64) (block : ByteArray) : Votes.Message :=
  Votes.cast (secretOf signer) kind slot block 50093

/-- The stake counted so far for votes of `kind` for `block` in `slot`. -/
def counted (p : Pool) (slot : UInt64) (kind : UInt8) (block : ByteArray) : UInt64 := Id.run do
  for t in p.tallies do
    if t.slot == slot then
      for x in t.heard do
        if x.kind == kind && x.block == block then
          return x.stake
  return 0

/-- The slot's tally as bytes: its ranks' marks, and for each message its kind, its ranks and its stake. -/
def tallyOf (p : Pool) (slot : UInt64) : String := Id.run do
  for t in p.tallies do
    if t.slot == slot then
      let mut s := s!"marks {Hex.encode t.marks}"
      for x in t.heard do
        s := s ++ s!"; kind {x.kind} ranks {Hex.encode x.ranks} stake {x.stake}"
      return s
  return "no tally"

def say (m : Option Votes.Message) : String :=
  match m with
  | none => "no certificate"
  | some c => s!"certificate of kind {c.kind}"

def main : IO Unit := do
  let mut keys : Array ByteArray := #[]
  for k in [0:7] do
    keys := keys.push ((Bls12381.generator.scale (secretOf k)).toBytes false)
  -- the slot's epoch: 4 validators; two others, of 3 and of 6
  let e4 := Epoch.read 1100 (file #[0, 1, 2, 3] #[50, 40, 30, 20] keys)
  let e3 := Epoch.read 1101 (file #[0, 1, 2] #[50, 40, 30] keys)
  let e6 := Epoch.read 1102 (file #[0, 1, 2, 3, 4, 5] #[50, 40, 30, 20, 10, 5] keys)
  let a := Sha256.hash "A".toUTF8
  let slot : UInt64 := 20
  -- rank 0 votes for A, counted against the slot's epoch
  let (p1, c1) := Pool.empty.vote e4 0 (vote 0 1 slot a) 50093
  IO.println s!"rank 0 for A, epoch of 4: counted {counted p1 slot 1 a}, {say c1}"
  IO.println s!"  tally: {tallyOf p1 slot}"
  -- the same slot, passed an epoch of 3: not counted, the Pool as it was
  let (p2, c2) := p1.vote e3 1 (vote 1 1 slot a) 50093
  IO.println s!"rank 1 for A, epoch of 3: counted {counted p2 slot 1 a}, {say c2}, Pool unchanged: {tallyOf p2 slot == tallyOf p1 slot && p2.tallies.size == p1.tallies.size}"
  -- the same slot, passed an epoch of 6 and a rank past the tally's: not counted either
  let (p3, c3) := p2.vote e6 5 (vote 5 1 slot a) 50093
  IO.println s!"rank 5 for A, epoch of 6: counted {counted p3 slot 1 a}, {say c3}, Pool unchanged: {tallyOf p3 slot == tallyOf p1 slot && p3.tallies.size == p1.tallies.size}"
  -- and a skip, passed an epoch of 6 at rank 2: not counted
  let (p4, c4) := p3.vote e6 2 (vote 2 3 slot ByteArray.empty) 50093
  IO.println s!"rank 2 to skip, epoch of 6: counted {counted p4 slot 3 ByteArray.empty}, {say c4}, Pool unchanged: {tallyOf p4 slot == tallyOf p1 slot}"
  -- votes passed the slot's own epoch count as before, up to a certificate
  let (p5, c5) := p4.vote e4 1 (vote 1 1 slot a) 50093
  IO.println s!"rank 1 for A, epoch of 4: counted {counted p5 slot 1 a}, {say c5}"
  let (p6, c6) := p5.vote e4 2 (vote 2 1 slot a) 50093
  IO.println s!"rank 2 for A, epoch of 4: counted {counted p6 slot 1 a}, {say c6}"
  IO.println s!"  tally: {tallyOf p6 slot}"
  -- another slot's first vote may be passed another epoch: its tally is made for that one
  let (p7, c7) := p6.vote e3 0 (vote 0 1 (slot + 1) a) 50093
  IO.println s!"slot {slot + 1}, rank 0 for A, epoch of 3: counted {counted p7 (slot + 1) 1 a}, {say c7}"
  IO.println s!"  tally: {tallyOf p7 (slot + 1)}"
  let (p8, c8) := p7.vote e4 1 (vote 1 1 (slot + 1) a) 50093
  IO.println s!"slot {slot + 1}, rank 1 for A, epoch of 4: counted {counted p8 (slot + 1) 1 a}, {say c8}, Pool unchanged: {tallyOf p8 (slot + 1) == tallyOf p7 (slot + 1)}"
