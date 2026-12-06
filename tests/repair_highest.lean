import RepairTile

/-! The last shred of a real saved slot answers a highest-index query only at or above its minimum. -/

def main : IO Unit := do
  let slot : UInt64 := 474319150
  let file ← IO.FS.readBinFile "tests/blocks/mainnet-474319150.block"
  let dir := "build/tests"
  let path := s!"{dir}/{slot}.block"
  let _ ← Sys.writeFileAtomic path file
  let count ← savedCount dir slot
  let peer := Sha256.hash "repair peer".toUTF8
  let key := Ed25519.publicKey peer
  for minimum in #[0, count - 1, count, count + 1] do
    let query := Repair.request Repair.highestWindowIndex peer key key 0 42 slot minimum
    let (rows, _) ← answer dir query
    if h : 0 < rows.size then
      let reply := rows[0]
      IO.println s!"minimum {minimum}: index {(Shred.parse reply).index}, nonce {Wire.u32 reply Shred.dataPayload}"
    else
      IO.println s!"minimum {minimum}: no reply"
  Sys.unlink path
