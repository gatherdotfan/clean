import RunReplay

/-! At most 2,000 validators are admitted to an epoch (`RunReplay.admission`, Agave's `MAX_ALPENGLOW_VOTE_ACCOUNTS`
and `VoteAccounts::clone_and_filter_for_vat`, v4.4.2, SIMD-0357). With more that could be, the stake of the first
left out, largest first, is found, and every validator with no more stake than that is left out too, so that
two with the same stake are never told apart by address.

The validators: vote accounts in today's layout, each with a BLS key and enough lamports. Their stakes: 2,001
different ones (the least is left out: 2,000 admitted); 2,001 where the 2,000th and 2,001st have the same stake
(both out: 1,999); 2,001 where the last eleven places share one stake (all eleven out: 1,990); exactly 2,000
(all in); and 2,001 where one has no stake (it is not eligible: the other 2,000 are in). Each is printed with
the least stake admitted and whether those admitted are still in order of address. Then `stakeAtRank` on a few
small lists, ties and the extremes of a word included. -/

open RunReplay

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

/-- A vote account's data (3,762 bytes, today's layout, with a BLS key), with credits ending at `epoch`. -/
def voteData (vote node : ByteArray) (bps : UInt64) (slot epoch : UInt64) : ByteArray := Id.run do
  let mut b := Wire.putU32 (ByteArray.emptyWithCapacity 3762) 3
  b := ((b ++ node) ++ node) ++ vote ++ vote
  b := Wire.putU64 (Wire.putU16 (Wire.putU16 b bps) 10000) 0
  b := (b.push 1 ++ Sha256.hash vote) ++ (Sha256.hash node).extract 0 16
  b := Wire.putU64 b 31
  for k in [0:31] do
    b := Wire.putU32 (Wire.putU64 (b.push 0) (slot - 30 + k.toUInt64)) (31 - k).toUInt64
  b := Wire.putU64 (b.push 1) (slot - 40)
  b := Wire.putU64 (Wire.putU64 b 1) epoch ++ node
  b := Wire.putU64 b 0
  b := Wire.putU64 (Wire.putU64 b slot) 1764800000
  while b.size < 3762 do
    b := b.push 0
  return b

/-- `n` validators, each able to pay its admission. -/
def validators (n : Nat) : Array Sbpf.Account := Id.run do
  let mut out : Array Sbpf.Account := Array.emptyWithCapacity n
  for i in [0:n] do
    let vote := key s!"vote {i}"
    out := out.push ⟨vote, Bank.voteProgram, 10000000000, voteData vote (key s!"node {i}") 500 40000 2, false⟩
  return out

def ordered (vs : Array Sbpf.Account) (admitted : Array Nat) : Bool := Id.run do
  for i in [1:admitted.size] do
    if hi : i < admitted.size then
      let a := admitted[i - 1]'(by omega)
      let b := admitted[i]
      if ha : a < vs.size then
        if hb : b < vs.size then
          if !Alpenglow.keyBefore vs[a].key vs[b].key then
            return false
  return true

/-- Validator `i`'s stake in case `c` (see `main`). -/
def stake (c i : Nat) : UInt64 :=
  if c == 1 then (if i == 0 then 2000 else (i + 1).toUInt64 * 1000)
  else if c == 2 then (if i < 11 then 7 else (i + 1).toUInt64 * 1000)
  else if c == 4 then i.toUInt64 * 1000
  else (i + 1).toUInt64 * 1000

def check (label : String) (c n : Nat) : IO Unit := do
  let machine := Sbpf.Machine.create ⟨0, 0, 2, 3, 0⟩ 200000
  let manifest := Snapshot.Manifest.failed ""
  let vs := validators n
  let mut after : Vector UInt64 vs.size := Vector.replicate vs.size 0
  for h : i in [0:vs.size] do
    after := after.set i (stake c i) h.upper
  let (admitted, isAdmitted, _) := admission machine manifest 1 2 admissionLamports vs after
  let mut least : UInt64 := 0xFFFFFFFFFFFFFFFF
  let mut flagged : Nat := 0
  for v in admitted do
    if h : v < vs.size then
      least := min least after[v]
  for h : v in [0:vs.size] do
    if isAdmitted[v]'h.upper then
      flagged := flagged + 1
  IO.println s!"{label}: {admitted.size} admitted (flagged {flagged}), least stake admitted {least}, in order of address {ordered vs admitted}"

def main : IO Unit := do
  check "2,001 different stakes" 0 2001
  -- (the 2,000th and 2,001st largest made equal)
  check "a tie at the last place" 1 2001
  check "eleven tied at the last places" 2 2001
  check "exactly 2,000" 3 2000
  check "2,001, one with no stake" 4 2001
  IO.println s!"stakeAtRank #[5, 9, 1] 0 = {stakeAtRank #[5, 9, 1] 0}, 1 = {stakeAtRank #[5, 9, 1] 1}, 2 = {stakeAtRank #[5, 9, 1] 2}, 3 = {stakeAtRank #[5, 9, 1] 3}"
  IO.println s!"stakeAtRank #[4, 4, 4, 2] 1 = {stakeAtRank #[4, 4, 4, 2] 1}, 3 = {stakeAtRank #[4, 4, 4, 2] 3}"
  IO.println s!"stakeAtRank #[0xFFFFFFFFFFFFFFFF, 0] 0 = {stakeAtRank #[0xFFFFFFFFFFFFFFFF, 0] 0}, 1 = {stakeAtRank #[0xFFFFFFFFFFFFFFFF, 0] 1}"
