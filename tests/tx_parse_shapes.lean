import Solana.Transaction

/-! Compare all truncations of legacy, v0 and v1 layouts, including transactions
inside a larger buffer. In the native fixture comparison every parse here also
checks every output field and offset against the old parser. -/

private def bytes (n seed : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  for i in [0:n] do
    out := out.push (seed + i).toUInt8
  return out

private def message : Tx.Message :=
  ⟨false, 1, 0, 1, #[bytes 32 11, bytes 32 99], bytes 32 45,
   #[⟨1, ByteArray.empty, ByteArray.empty⟩, ⟨0, bytes 131 111, bytes 200 209⟩],
   #[], false, ByteArray.empty⟩

private def encoded (m : Tx.Message) : ByteArray :=
  let tx : Tx.Transaction := ⟨#[bytes 64 222], m, m.serialize, ""⟩
  tx.serialize

private def check (wire : ByteArray) : Bool := Id.run do
  let off := 5
  let padded := bytes off 9 ++ wire ++ bytes 7 11
  let (tx, stop) := Tx.parseAt padded off
  if tx.error != "" || stop != off + wire.size || tx.serialize != wire then return false
  for n in [0:wire.size] do
    let (short, failedAt) := Tx.parseAt (padded.extract 0 (off + n)) off
    if short.error == "" || failedAt != Wire.bad then return false
  return true

def main : IO Unit := do
  let legacy := encoded message
  IO.println s!"legacy round trip and every truncation: {check legacy}"
  -- Put a two-byte encoding of zero in the first instruction's accounts length.
  let ixAt := 1 + 64 + 3 + 1 + 64 + 32 + 1
  let longer := (legacy.extract 0 (ixAt + 1)).push 128 ++ legacy.extract (ixAt + 1) legacy.size
  IO.println s!"multi-byte zero length: {check longer}"
  let lookups : Array Tx.Lookup := #[
    ⟨bytes 32 77, ByteArray.empty, bytes 129 1⟩,
    ⟨bytes 32 41, bytes 4 2, ByteArray.empty⟩]
  let v0 := { message with
    versioned := true,
    lookups := lookups }
  IO.println s!"two address tables: {check (encoded v0)}"
  let mut valid := 0
  for mask in [0:32] do
    if mask % 4 == 0 || mask % 4 == 3 then
      let words := (if mask % 4 == 3 then 2 else 0) + mask / 4 % 2 + mask / 8 % 2 + mask / 16 % 2
      let v1 := { message with
        v1 := true,
        config := Wire.putU32 ByteArray.empty mask.toUInt64 ++ bytes (4 * words) 56 }
      if check (encoded v1) then valid := valid + 1
  IO.println s!"v1 settings masks passing all truncations: {valid}"
  let (unknown, stop) := Tx.parseAt (legacy.set! 65 0x82) 0
  IO.println s!"unknown version: {unknown.error}, bad offset: {stop == Wire.bad}"
