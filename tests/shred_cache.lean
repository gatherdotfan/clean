import Solana.Block

/-! The first shred authenticates its set. A second authentic shred should reuse that entry
and be refused if the cache associates its root with another set's signature. -/

def main : IO Unit := do
  let file ← IO.FS.readBinFile "tests/blocks/mainnet-474319150.block"
  let leader := file.extract 8 40
  let first := file.extract 104 (104 + Shred.dataPayload)
  let next := file.extract (104 + Shred.dataPayload) (104 + 2 * Shred.dataPayload)
  let (ok, cache) := Block.fromLeader leader #[] first
  let (again, cache2) := Block.fromLeader leader cache next
  if h : 0 < cache.size then
    let entry := cache[0]'h
    let root := Block.rootOf first
    IO.println s!"cached root: {Wire.eqAt entry 0 root 0 32}, cached leader signature: {Wire.eqAt entry 32 first 0 64}"
    -- Substitute the next set's recorded signature in the bytes the cache retained.
    let otherSet := 104 + 32 * Shred.dataPayload
    let otherSignature := file.extract otherSet (otherSet + 64)
    let stale := entry.extract 0 32 ++ otherSignature.extract 0 (entry.size - 32)
    let (accepted, _) := Block.fromLeader leader #[stale] next
    IO.println s!"different cached signature rejected: {!accepted}"
  IO.println s!"both authentic shreds accepted: {ok && again}, cache entries: {cache2.size}"
