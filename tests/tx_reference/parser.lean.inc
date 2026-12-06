-- The parsers on main at dacc3ac, before P15a. Included only in the fixture comparison.
private def parseV1Before (b : ByteArray) (at_ : Nat) : Transaction × Nat := Id.run do
  if b.size < 42 || at_ > b.size - 42 then
    return (failed "the message header is truncated", Wire.bad)
  let signers := (Wire.u8 b (at_ + 1)).toNat
  let mask := Wire.u32 b (at_ + 4)
  let ixCount := (Wire.u8 b (at_ + 40)).toNat
  let keyCount := (Wire.u8 b (at_ + 41)).toNat
  -- the settings present: a priority fee is two words, the others one each
  let settings := (if mask &&& 3 != 0 then 8 else 0) + (if mask &&& 4 != 0 then 4 else 0)
    + (if mask &&& 8 != 0 then 4 else 0) + (if mask &&& 16 != 0 then 4 else 0)
  let keysAt := at_ + 42
  let headersAt := keysAt + 32 * keyCount + settings
  let mut o := headersAt + 4 * ixCount
  if mask >= 32 || (mask &&& 3 != 0 && mask &&& 3 != 3) || signers == 0 || signers > keyCount || o > b.size then
    return (failed "the message is malformed", Wire.bad)
  let mut keys : Array ByteArray := Array.emptyWithCapacity keyCount
  for i in [0:keyCount] do
    keys := keys.push (b.extract (keysAt + 32 * i) (keysAt + 32 * i + 32))
  let mut instructions : Array Compiled := Array.emptyWithCapacity ixCount
  for i in [0:ixCount] do
    let h := headersAt + 4 * i
    let accounts := (Wire.u8 b (h + 1)).toNat
    let dataLen := (Wire.u16 b (h + 2)).toNat
    if o > b.size || o + accounts + dataLen > b.size then
      return (failed "an instruction is truncated", Wire.bad)
    instructions := instructions.push ⟨(Wire.u8 b h).toNat, b.extract o (o + accounts), b.extract (o + accounts) (o + accounts + dataLen)⟩
    o := o + accounts + dataLen
  if o > b.size || o + 64 * signers > b.size then
    return (failed "the signatures are truncated", Wire.bad)
  let mut signatures : Array ByteArray := Array.emptyWithCapacity signers
  for i in [0:signers] do
    signatures := signatures.push (b.extract (o + 64 * i) (o + 64 * i + 64))
  let config := b.extract (at_ + 4) (at_ + 8) ++ b.extract (keysAt + 32 * keyCount) headersAt
  return (⟨signatures, ⟨false, signers, (Wire.u8 b (at_ + 2)).toNat, (Wire.u8 b (at_ + 3)).toNat, keys,
    b.extract (at_ + 8) (at_ + 40), instructions, Array.emptyWithCapacity 0, true, config⟩, b.extract at_ o, ""⟩,
    o + 64 * signers)

/-- Parses the transaction that starts at offset `at_` of `b`. Returns it and the offset just past it
(`Wire.bad` if it is malformed). Every length comes from the input and is checked against it. -/
private def parseAtBefore (b : ByteArray) (at_ : Nat) : Transaction × Nat := Id.run do
  if Wire.u8 b at_ == 0x81 then
    return parseV1Before b at_
  let count := Wire.varint b at_
  let first := Wire.skipVarint b at_
  if count == 0 || first > b.size || count.toNat > (b.size - first) / 64 then
    return (failed "the signatures are truncated", Wire.bad)
  let mut o := first + 64 * count.toNat
  let mut signatures : Array ByteArray := Array.emptyWithCapacity count.toNat
  for i in [0:count.toNat] do
    signatures := signatures.push (b.extract (first + 64 * i) (first + 64 * i + 64))
  let start := o
  let mut versioned := false
  if Wire.u8 b o >= 0x80 then
    if Wire.u8 b o != 0x80 then
      return (failed "unknown message version", Wire.bad)
    versioned := true
    o := o + 1
  if !(Wire.ok (Wire.adv b o 3)) then
    return (failed "the message header is truncated", Wire.bad)
  let signers := (Wire.u8 b o).toNat
  let readonlySigned := (Wire.u8 b (o + 1)).toNat
  let readonlyUnsigned := (Wire.u8 b (o + 2)).toNat
  o := o + 3
  let keyCount := Wire.varint b o
  let keysAt := Wire.skipVarint b o
  -- the keys, then the blockhash
  if keysAt > b.size || keyCount.toNat >= (b.size - keysAt) / 32 then
    return (failed "the account keys are truncated", Wire.bad)
  o := keysAt + 32 * keyCount.toNat + 32
  let mut keys : Array ByteArray := Array.emptyWithCapacity keyCount.toNat
  for i in [0:keyCount.toNat] do
    keys := keys.push (b.extract (keysAt + 32 * i) (keysAt + 32 * i + 32))
  let blockhash := b.extract (o - 32) o
  let ixCount := Wire.varint b o
  o := Wire.skipVarint b o
  if !(Wire.ok o) || ixCount > b.size.toUInt64 then
    return (failed "the instructions are truncated", Wire.bad)
  let mut instructions : Array Compiled := Array.emptyWithCapacity ixCount.toNat
  for _ in [0:ixCount.toNat] do
    let program := (Wire.u8 b o).toNat
    let accountsAt := Wire.adv b o 1
    let dataAt := afterBytes b accountsAt
    let next := afterBytes b dataAt
    if !(Wire.ok next) then
      return (failed "an instruction is truncated", Wire.bad)
    instructions := instructions.push ⟨program, bytesAt b accountsAt, bytesAt b dataAt⟩
    o := next
  let mut lookups : Array Lookup := Array.emptyWithCapacity 0
  if versioned then
    let tableCount := Wire.varint b o
    o := Wire.skipVarint b o
    if !(Wire.ok o) || tableCount > b.size.toUInt64 then
      return (failed "the address table lookups are truncated", Wire.bad)
    for _ in [0:tableCount.toNat] do
      let writableAt := Wire.adv b o 32
      let readonlyAt := afterBytes b writableAt
      let next := afterBytes b readonlyAt
      if !(Wire.ok next) then
        return (failed "an address table lookup is truncated", Wire.bad)
      lookups := lookups.push ⟨b.extract o writableAt, bytesAt b writableAt, bytesAt b readonlyAt⟩
      o := next
  return (⟨signatures, ⟨versioned, signers, readonlySigned, readonlyUnsigned, keys, blockhash, instructions, lookups, false,
    ByteArray.empty⟩, b.extract start o, ""⟩, o)

private def sameByteArrays (a b : Array ByteArray) : Bool := Id.run do
  if a.size != b.size then return false
  for h : i in [0:a.size] do
    if a[i]'h.upper != b[i]! then return false
  return true

private def sameResult (before after : Transaction × Nat) : Bool := Id.run do
  let (a, stopA) := before
  let (b, stopB) := after
  let m := a.message
  let n := b.message
  if stopA != stopB || a.error != b.error || a.signed != b.signed || !sameByteArrays a.signatures b.signatures ||
      m.versioned != n.versioned || m.v1 != n.v1 || m.signers != n.signers ||
      m.readonlySigned != n.readonlySigned || m.readonlyUnsigned != n.readonlyUnsigned ||
      !sameByteArrays m.keys n.keys || m.blockhash != n.blockhash || m.config != n.config ||
      m.instructions.size != n.instructions.size || m.lookups.size != n.lookups.size then
    return false
  for h : i in [0:m.instructions.size] do
    let x := m.instructions[i]'h.upper
    let y := n.instructions[i]!
    if x.program != y.program || x.accounts != y.accounts || x.data != y.data then
      return false
  for h : i in [0:m.lookups.size] do
    let x := m.lookups[i]'h.upper
    let y := n.lookups[i]!
    if x.table != y.table || x.writable != y.writable || x.readonly != y.readonly then
      return false
  return true

def parseAt (b : ByteArray) (at_ : Nat) : Transaction × Nat :=
  let current := parseAtCurrent b at_
  if sameResult (parseAtBefore b at_) current then current
  else panic! s!"Tx.parseAt differs from dacc3ac at byte {at_} of {b.size}"
