import Solana.Wire

/-!
# What a signature costs, two ways

Agave charges a transaction 5,000 lamports a signature (`FeeStructure::default()`), whatever the
cluster, and burns half of it (`fee_distribution.rs`: "burn percent is statically 50%"). Those are
constants there too.

What the cluster's genesis sets is the fee rate governor (`solana-fee-calculator`): each bank derives
its own `lamports_per_signature` from its parent's and from the signatures the parent processed
(`FeeRateGovernor::new_derived`). That number is not what a transaction pays: it is what the bank
registers with its blockhash, and so what the RecentBlockhashes sysvar says of each blockhash, and what
a durable nonce records when it advances (the number registered with the last blockhash).

On mainnet (a target of 10,000 lamports at 20,000 signatures a slot) it stays at the minimum, 5,000, for
as long as no slot has more than 10,000 signatures. On a cluster whose genesis sets no target number of
signatures, it is the genesis's target, whatever that is.
-/

namespace FeeRate

/-- What a transaction pays a signature (Agave's `FeeStructure::default().lamports_per_signature`). -/
def perSignature : UInt64 := 5000

/-- What of the governor decides the number: the target lamports a signature and signatures a slot. (The
bank serializes the minimum, the maximum and the burn percent too: the first two are worked out anew from
the target at each bank, and the burn is 50% whatever it says.) -/
structure Governor where
  targetLamports : UInt64
  targetSignatures : UInt64
  deriving Inhabited

/-- Mainnet's: 10,000 lamports at 20,000 signatures a slot (Agave's defaults). -/
def mainnet : Governor := ⟨10000, 20000⟩

/-- The governor from its 33 bytes in a bank's manifest. -/
def ofBytes (b : ByteArray) : Governor :=
  if b.size < 33 then mainnet else ⟨Wire.u64 b 0, Wire.u64 b 8⟩

/-- A bank's lamports a signature, from its parent's (`parent`) and the signatures its parent processed
(Agave's `FeeRateGovernor::new_derived`). Between half the target and ten times it, the bank moves toward
what the parent's signatures call for, by a twentieth of the target at a time. -/
def derive (g : Governor) (parent signatures : UInt64) : UInt64 :=
  if g.targetSignatures == 0 then g.targetLamports
  else
    let low : UInt64 := max (1 : UInt64) (g.targetLamports / 2)
    let high : UInt64 := g.targetLamports * 10
    let counted : UInt64 := min signatures (0xFFFFFFFF : UInt64)
    let desired : UInt64 := min high (max low (g.targetLamports * counted / g.targetSignatures))
    if desired == parent then desired
    else
      let step : UInt64 := max (1 : UInt64) (g.targetLamports / 20)
      let moved : UInt64 := if desired > parent then parent + step else parent - step
      min high (max low moved)

end FeeRate
