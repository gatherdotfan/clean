import Crypto.Ed25519
import Crypto.Sha256
import Crypto.Blake3
import Solana.Entry
import Sys

/-! Per-operation cost (µs, best of 5 rounds) of the crypto a block, a snapshot and PoH use. -/

def best (xs : Array UInt64) : UInt64 := Id.run do
  let mut m : UInt64 := 0xFFFFFFFFFFFFFFFF
  for x in xs do
    if x < m then
      m := x
  return m

def main : IO Unit := do
  let seed := Sha256.hash "seed".toUTF8
  let pk := Ed25519.publicKey seed
  let msg := Sha256.hash "message".toUTF8 ++ Sha256.hash "more".toUTF8
  let sig := Ed25519.sign seed pk msg
  let mut tv : Array UInt64 := #[]
  let mut th : Array UInt64 := #[]
  let mut tc : Array UInt64 := #[]
  let mut tb : Array UInt64 := #[]
  let mut tr : Array UInt64 := #[]
  let mut ok := 0
  for r in [0:5] do
    let t0 ← Sys.nowUs
    for i in [0:20] do
      if Ed25519.verify pk sig (if i == 1000 + r then ByteArray.empty else msg) then
        ok := ok + 1
    let t1 ← Sys.nowUs
    -- PoH: sha256 of 32 bytes, 20000 times in a chain
    let h := Entry.iterate (if r == 99 then ByteArray.empty else seed) 20000
    let t2 ← Sys.nowUs
    -- the compression alone, on a prepared block, as many times
    let mut st := Fast.pushZeros ByteArray.empty 32
    let block := Fast.pushZeros (seed.push 0x80) 31
    for _ in [0:20000] do
      st := Fast.Ref.sha256Blocks st block 0 1
    let t3 ← Sys.nowUs
    -- lattice hash: blake3 xof 2048 bytes of a 200-byte account, 50 times
    let acct := Fast.pushZeros seed 168
    let mut xb := 0
    for i in [0:50] do
      xb := xb + (Blake3.xof (if i == 1000 + r then ByteArray.empty else acct) 2048).size
    let t4 ← Sys.nowUs
    -- signature Merkle root of 200 signatures
    let mut sigs : Array ByteArray := #[]
    for _ in [0:200] do
      sigs := sigs.push sig
    let root := Entry.signatureRoot sigs
    let t5 ← Sys.nowUs
    tv := tv.push ((t1 - t0) / 20)
    th := th.push (t2 - t1)
    tc := tc.push (t3 - t2)
    tb := tb.push ((t4 - t3) / 50)
    tr := tr.push (t5 - t4)
    ok := ok + h.size + st.size + xb + root.size
  IO.println s!"ed25519_verify_us={best tv} poh_20000_us={best th} sha_compress_20000_us={best tc} blake3_xof2048_us={best tb} sigroot200_us={best tr} ok={ok}"
