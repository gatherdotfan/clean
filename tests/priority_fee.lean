import Solana.Bank

/-! The priority fee of a legacy or version 0 transaction: its compute-unit price (millionths of a lamport)
times its compute-unit limit, rounded up to a whole lamport, and at most what 64 bits hold. Agave works it
out in 128 bits (`get_prioritization_fee`, compute-budget/src/compute_budget_limits.rs:61 in Agave 4.3.2),
so neither the product nor the rounding can wrap, and it saturates only when the fee itself is past 64
bits. The expected numbers are Agave's formula, worked out in unbounded integers.

- **Small and exact**: a price of 1 for one unit costs a lamport; 999,999 rounds up to one; 1,000,001
  to two; a limit of zero costs nothing, whatever the price.
- **A high price on a small limit** is not past 64 bits: 20,000,000,000,000 for 1,000 units is
  20,000,000,000 lamports, and the highest price for one unit 18,446,744,073,710.
- **The product near 2^64**: 13,176,245,766,935 for 1,400,000 units is 18,446,744,073,709 lamports;
  the rounding must not wrap it to nothing.
- **Past 64 bits**: the highest price for 1,400,000 units saturates.
- **Charged**: a transaction at 20,000,000,000,000 for 1,000 units pays that and its signature. -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

/-- A legacy message that only sets its unit limit and its unit price. -/
def priced (payer blockhash : ByteArray) (price limit : UInt64) : Tx.Message :=
  let setLimit : Tx.Compiled := ⟨1, ByteArray.empty, Wire.putU32 (ByteArray.empty.push 2) limit⟩
  let setPrice : Tx.Compiled := ⟨1, ByteArray.empty, Wire.putU64 (ByteArray.empty.push 3) price⟩
  ⟨false, 1, 0, 1, #[payer, Sbpf.computeBudgetProgram], blockhash, #[setLimit, setPrice], #[], false, ByteArray.empty⟩

def main : IO Unit := do
  let payer := Ed25519.publicKey (key "payer")
  let blockhash := key "blockhash"
  let cases : Array (UInt64 × UInt64) := #[(1, 1), (999999, 1), (1000000, 1), (1000001, 1), (5, 0),
    (123456789, 200000), (20000000000000, 1000), (0xFFFFFFFFFFFFFFFF, 1), (18446744073709551, 1000),
    (0xFFFFFFFFFFFFFFFF, 0), (13176245766935, 1400000), (13176245766936, 1400000), (0xFFFFFFFFFFFFFFFF, 1400000)]
  for c in cases do
    let price := c.1
    let limit := c.2
    let msg := priced payer blockhash price limit
    let b := Bank.budget msg msg.keys
    IO.println s!"price {price} for {limit} units: priority fee {b.priority}{if b.error != "" then s!" ({b.error})" else ""}"
  -- the fee charged: one signature and the priority fee
  let bank := ((Bank.create ⟨5, 0, 0, 0, 0⟩).withBlockhash blockhash).set ⟨payer, Sbpf.systemProgram, 1000000000000, ByteArray.empty, false⟩
  let r := bank.process (Tx.sign (priced payer blockhash 20000000000000 1000) #[key "payer"]) true
  IO.println s!"charged at 20000000000000 for 1000 units: {if r.error == "" then "success" else r.error}, fee {r.fee}, payer left {(r.bank.get payer).lamports}"
