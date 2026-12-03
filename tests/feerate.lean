import Solana.FeeRate
import Solana.Bank

/-! The lamports a signature a bank registers with its blockhash (`FeeRate.derive`), against Agave's
`FeeRateGovernor::new_derived` (`solana-fee-calculator` 3.4.0) and its tests.

- **Agave's tests**: from Agave's default governor (no number yet) at the target signatures, the
  minimum, half the target (`test_fee_rate_governor_derived_default`). A target of 100 at 100 signatures
  ramps up by 5 a bank to 1,000 under endless signatures, down to 50 under none, and back to 100 at the
  target (`test_fee_rate_governor_derived_adjust`).
- **Mainnet** (10,000 at 20,000 signatures): 5,000 for as long as no slot has more than 10,000 signatures,
  so the 5,000 the client used to hard-code. One more and the next bank's is 5,500.
- **A genesis without a target number of signatures** (the local cluster's `--target-signatures-per-slot
  0`): the genesis's target, whatever the signatures. With a target of 10,000, the recent blockhashes and
  the nonces record 10,000, not 5,000.
- **What a signature costs** stays Agave's constant 5,000, whatever the governor. -/

def ramp (g : FeeRate.Governor) (start sigs : UInt64) : UInt64 × Nat := Id.run do
  let mut lps := start
  let mut steps := 0
  for _ in [0:1000] do
    let next := FeeRate.derive g lps sigs
    if next == lps then
      return (lps, steps)
    lps := next
    steps := steps + 1
  return (lps, steps)

def main : IO Unit := do
  -- Agave's tests
  IO.println s!"Agave's default governor, from none, at 20,000 signatures: {FeeRate.derive FeeRate.mainnet 0 20000}"
  let small : FeeRate.Governor := ⟨100, 100⟩
  let first := FeeRate.derive small 0 0
  let (up, upSteps) := ramp small first 0xFFFFFFFFFFFFFFFF
  let (down, downSteps) := ramp small up 0
  let (target, targetSteps) := ramp small down 100
  IO.println s!"a target of 100 at 100 signatures: first {first}; up to {up} in {upSteps} banks; down to {down} in {downSteps}; at the target, {target} in {targetSteps}"
  -- mainnet
  let mut line := ""
  for sigs in (#[0, 2000, 8000, 10000, 10001, 10002, 15000, 40000, 1000000] : Array UInt64) do
    line := line ++ s!" {sigs}:{FeeRate.derive FeeRate.mainnet 5000 sigs}"
  IO.println s!"mainnet, from 5,000, signatures:next bank's{line}"
  IO.println s!"mainnet, from 5,500 at 4,000 signatures: {FeeRate.derive FeeRate.mainnet 5500 4000}; from 100,000 at endless: {FeeRate.derive FeeRate.mainnet 100000 0xFFFFFFFFFFFFFFFF}"
  -- no target number of signatures
  let local5000 : FeeRate.Governor := ⟨5000, 0⟩
  let local10000 : FeeRate.Governor := ⟨10000, 0⟩
  IO.println s!"no target number of signatures: a target of 5,000 gives {FeeRate.derive local5000 5000 0} and {FeeRate.derive local5000 0 99999}; of 10,000, {FeeRate.derive local10000 5000 3} and {FeeRate.derive local10000 10000 0}"
  -- the governor from its bytes, as a manifest holds it
  let bytes := (Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 ByteArray.empty 10000) 0) 10000) 10000).push 50
  let g := FeeRate.ofBytes bytes
  IO.println s!"from 33 bytes: {g.targetLamports} at {g.targetSignatures}; from 32: {(FeeRate.ofBytes (bytes.extract 0 32)).targetLamports} (mainnet's)"
  -- a transfer costs 5,000 a signature whatever the bank registered
  let payer := Ed25519.publicKey (Sha256.hash "payer".toUTF8)
  let alice := Ed25519.publicKey (Sha256.hash "alice".toUTF8)
  let blockhash := Sha256.hash "blockhash".toUTF8
  let bank0 := ((Bank.create ⟨5, 0, 0, 0, 0⟩).withBlockhash blockhash).set ⟨payer, Sbpf.systemProgram, 5000000000, ByteArray.empty, false⟩
  let bank : Bank.Bank := { bank0 with lamportsPerSignature := 10000 }
  let move : Tx.Instruction := ⟨Sbpf.systemProgram, #[⟨payer, true, true⟩, ⟨alice, false, true⟩], Wire.putU64 (Wire.putU32 ByteArray.empty 2) 1000000000⟩
  let r := bank.process (Tx.sign (Tx.compile payer #[move] blockhash) #[Sha256.hash "payer".toUTF8]) true
  IO.println s!"a transfer at a bank that registered {bank.lamportsPerSignature}: {if r.error == "" then "success" else r.error}, fee {r.fee}"
