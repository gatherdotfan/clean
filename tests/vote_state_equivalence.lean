import Solana.Alpenglow
import Sys

/-! Compare the compact wire encoding, padded account data and all parsed fields to the
pre-optimization reader and writer. The corpus test uses the same comparisons. -/

namespace VoteStateEquivalence

open Alpenglow

def oldByEpoch (voters : ByteArray) : ByteArray := Id.run do
  let count := min (Wire.u64 voters 0).toNat ((voters.size - min voters.size 8) / 40)
  let mut entries : Array ByteArray := Array.emptyWithCapacity count
  for k in [0:count] do
    let e := voters.extract (8 + 40 * k) (48 + 40 * k)
    let epoch := Wire.u64 e 0
    -- (insertion: an equal epoch is replaced, a larger one moves along)
    let mut placed := false
    let mut next : Array ByteArray := Array.emptyWithCapacity (entries.size + 1)
    for x in entries do
      if !placed && Wire.u64 x 0 == epoch then
        next := next.push e
        placed := true
      else if !placed && Wire.u64 x 0 > epoch then
        next := (next.push e).push x
        placed := true
      else
        next := next.push x
    entries := if placed then next else next.push e
  let mut out := Wire.putU64 (ByteArray.emptyWithCapacity (8 + 40 * entries.size)) entries.size.toUInt64
  for x in entries do
    out := out ++ x
  return out

def oldRead (d key : ByteArray) : VoteState := Id.run do
  if short : d.size < 200 then
    return notVoteState
  else
  let layout := Wire.u32 d 0
  if layout == 0 || layout > 3 then
    return notVoteState
  let withKey := if d[144]'(by omega) == 1 then 193 else 145
  let mut o := if layout < 3 then 69 else withKey
  let votesAt := o
  let count := Wire.u64 d o
  if count > 64 then
    return notVoteState
  o := o + 8 + (if layout == 1 then 12 * count.toNat else 13 * count.toNat)
  if h : o + 9 > d.size then
    return notVoteState
  else
  let hasRoot := d[o]'(by omega) == 1
  let root := if hasRoot then Wire.u64 d (o + 1) else 0
  let votesEnd := o
  o := if hasRoot then o + 9 else o + 1
  let votersAt := o
  let voters := Wire.u64 d o
  if voters > 64 then
    return notVoteState
  let votersEnd := o + 8 + 40 * voters.toNat
  o := if layout < 3 then votersEnd + 1545 else votersEnd
  if o + 8 > d.size then
    return notVoteState
  let creditsCount := Wire.u64 d o
  if creditsCount > 128 || o + 8 + 24 * creditsCount.toNat + 16 > d.size then
    return notVoteState
  let credits := d.extract (o + 8) (o + 8 + 24 * creditsCount.toNat)
  let after := o + 8 + 24 * creditsCount.toNat
  let mut head := d.extract 0 votesAt
  let mut votes := d.extract votesAt votesEnd
  if layout < 3 then
    let node := d.extract 4 36
    head := Wire.putU32 (ByteArray.emptyWithCapacity 145) 3 ++ node ++ d.extract 36 68 ++ key ++ node
    head := (Wire.putU64 (Wire.putU16 (Wire.putU16 head ((d[68]'(by omega)).toUInt64 * 100)) 10000) 0).push 0
  if layout == 1 then
    -- (a vote gains a first byte: how late it landed, unknown)
    votes := d.extract votesAt (votesAt + 8)
    for k in [0:count.toNat] do
      votes := votes.push 0 ++ d.extract (votesAt + 8 + 12 * k) (votesAt + 20 + 12 * k)
  return ⟨true, head, votes, hasRoot, root, oldByEpoch (d.extract votersAt votersEnd), credits, Wire.u64 d after, Wire.u64 d (after + 8), d.size⟩

def oldSerial (s : VoteState) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 3762
  b := b ++ s.head ++ s.votes
  if s.hasRoot then
    b := Wire.putU64 (b.push 1) s.root
  else
    b := b.push 0
  b := b ++ s.voters
  b := Wire.putU64 b (s.credits.size / 24).toUInt64 ++ s.credits
  return Wire.putU64 (Wire.putU64 b s.timestampSlot) s.timestamp

def oldBytes (s : VoteState) : ByteArray :=
  let b := oldSerial s
  if b.size > s.size then ByteArray.empty else Fast.pushZeros b (s.size - b.size)

def same (before after : VoteState) : Bool :=
  before.ok == after.ok && before.head == after.head && before.votes == after.votes &&
  before.hasRoot == after.hasRoot && before.root == after.root && before.voters == after.voters &&
  before.credits == after.credits && before.timestampSlot == after.timestampSlot &&
  before.timestamp == after.timestamp && before.size == after.size &&
  oldSerial before == after.serial && oldBytes before == after.bytes

def agrees (data key : ByteArray) : Bool :=
  let oldParsed := if data.size >= 200 && Wire.u32 data 0 == 3 then oldRead data ByteArray.empty else notVoteState
  same (oldRead data key) (Alpenglow.VoteState.read data key) &&
    same oldParsed (Alpenglow.VoteState.parse data)

end VoteStateEquivalence

namespace Generated

def pattern (size seed : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity size
  for i in [0:size] do b := b.push (i + seed).toUInt8
  return b

/-- All three on-disk layouts. The legacy ring is filled with 32 distinct prior voters.
The last lockout exercises all 32 confirmation bits; the other votes include the tower maximum. -/
def account (layout nv na nc : Nat) (root : Bool) : ByteArray := Id.run do
  let mut b := Wire.putU32 (ByteArray.emptyWithCapacity 12000) layout.toUInt64
  b := b ++ pattern (if layout == 3 then 128 else 64) 7
  if layout == 3 then
    b := (Wire.putU64 (Wire.putU16 (Wire.putU16 b 2345) 10000) 77).push (if root then 1 else 0)
    if root then b := b ++ pattern 48 101
  else
    b := b.push 99
  b := Wire.putU64 b nv.toUInt64
  for i in [0:nv] do
    if layout != 1 then b := b.push (i + 1).toUInt8
    b := Wire.putU32 (Wire.putU64 b (30000 + i.toUInt64)) (if i + 1 == nv then 0xffffffff else 31)
  b := b.push (if root then 1 else 0)
  if root then b := Wire.putU64 b 0xffffffffffffffff
  b := Wire.putU64 b na.toUInt64
  for i in [0:na] do
    -- Vary the keys for duplicate epochs so the old last-entry-wins rule is observable.
    let epoch := if root then (na - i) / 2 else i
    b := Wire.putU64 b epoch.toUInt64 ++ pattern 32 (19 + i)
  if layout < 3 then
    for i in [0:32] do
      b := b ++ pattern 32 (31 + i)
      b := Wire.putU64 (Wire.putU64 b i.toUInt64) (i + 1).toUInt64
    b := (Wire.putU64 b 31).push 0
  b := Wire.putU64 b nc.toUInt64
  for i in [0:nc] do
    b := Wire.putU64 (Wire.putU64 (Wire.putU64 b i.toUInt64) (90 + i.toUInt64)) (45 + i.toUInt64)
  return Wire.putU64 (Wire.putU64 b 0xffff000011112222) 0x8000000000000001

end Generated

def main : IO Unit := do
  let key := Generated.pattern 32 41
  let mut passed := 0
  for layout in [1:4] do
    for dims in #[(0, 0, 0), (1, 1, 1), (31, 2, 64), (64, 64, 128),
        (65, 1, 1), (1, 65, 1), (1, 1, 129)] do
      let (nv, na, nc) := dims
      for root in #[false, true] do
        let wire := Generated.account layout nv na nc root
        -- Pad with nonzero bytes: bytes must clear them, and serial must omit them.
        let data := wire ++ Generated.pattern (16 + (200 - wire.size)) 35
        let valid := nv <= 64 && na <= 64 && nc <= 128
        if (Alpenglow.VoteState.read data key).ok == valid && VoteStateEquivalence.agrees data key then
          passed := passed + 1
        else
          IO.println s!"different layout {layout}, votes {nv}, voters {na}, credits {nc}, root {root}"
  IO.println s!"{passed}/42 vote accounts agree on every field and both encodings"

  let wire := Generated.account 3 2 3 4 true
  let mut rejected := 0
  for data in #[wire.extract 0 199, wire.extract 0 (wire.size - 1), wire.set! 0 0, wire.set! 0 4] do
    if !(Alpenglow.VoteState.read data key).ok && VoteStateEquivalence.agrees data key then
      rejected := rejected + 1
  IO.println s!"{rejected}/4 truncated or unsupported layouts agree"

  let state := Alpenglow.VoteState.parse wire
  let compact := state.serial
  if Fast.compiled then
    let reserved ← Mem.load64 (Unsafe.addr compact + 16)
    if reserved != compact.size.toUInt64 then
      IO.println s!"compact writer reserved {reserved} bytes for {compact.size} bytes"
  let small := { state with size := compact.size - 1 }
  let exact := { state with size := compact.size }
  let large := { state with size := compact.size + 5000 }
  let mut sized := true
  for s in #[small, exact, large] do
    sized := sized && VoteStateEquivalence.same s s
  IO.println s!"compact and padded encodings at the size boundary: {sized && small.bytes.isEmpty && exact.bytes == compact}"
