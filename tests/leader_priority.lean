import Solana.Leader

/-! How a leader ranks a transaction (`Leader.priority`): the fee it keeps for the block (the priority fee and
half the fee per signature) in millionths of a lamport per unit of its estimated cost. Agave saturates each
step, the sum and the product (`calculate_priority_and_cost`, core/src/transaction_priority.rs:32-65, with
`calculate_reward_and_burn_fee_details`, runtime/src/bank/fee_distribution.rs:97-106, in Agave 4.3), so a
higher fee never ranks lower. A version 1 message states its priority fee in lamports, any 64-bit number;
here the same transfer at rising fees, one signature, a limit of 1,000 units. -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

def main : IO Unit := do
  let payer := Ed25519.publicKey (key "payer")
  let alice := Ed25519.publicKey (key "alice")
  let transfer := Wire.putU64 (Wire.putU32 ByteArray.empty 2) 1000000000
  let fees : Array UInt64 := #[0, 1000000, 1000000000000, 1099511627775, 1099511627776, 18446744073709,
    18446744073710, 9223372036854775808, 18446744073709549115, 18446744073709549116, 0xFFFFFFFFFFFFFFFF]
  let mut last : UInt64 := 0
  let mut ordered := true
  for fee in fees do
    -- the budget: a priority fee (mask bits 1 and 2) and a unit limit (bit 4)
    let config := Wire.putU32 (Wire.putU64 (Wire.putU32 ByteArray.empty 7) fee) 1000
    let msg : Tx.Message := ⟨true, 1, 0, 1, #[payer, alice, Sbpf.systemProgram], key "blockhash",
      #[⟨2, (ByteArray.empty.push 0).push 1, transfer⟩], #[], true, config⟩
    let tx : Tx.Transaction := ⟨#[Sbpf.zeros ByteArray.empty 64], msg, ByteArray.empty, ""⟩
    let p := Leader.priority tx
    IO.println s!"fee {fee}: priority {p}"
    if p < last then
      ordered := false
    last := p
  IO.println s!"a higher fee never ranks lower: {ordered}"
