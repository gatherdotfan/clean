import Solana.Leader

/-! A block's cost tracker (`Leader.Tracker.add`) must change its arrays in place: a received block's
transactions are each added to it on the executor's one thread. When `add` kept the tracker it was given
(to return it should a limit be gone over) while it changed the arrays, each transaction copied all of them,
and took a reference to every address written so far again: the 40,000 transactions below, each writing two
new accounts, would copy about 2.4 billion entries (minutes) instead of finishing in milliseconds. Native
only: the official interpreter takes minutes here. -/

/-- A 32-byte address of its own for each `n` (bytes 8 to 24 are those `Sbpf.slotOf` places it by). -/
def keyOf (n : UInt64) : ByteArray :=
  Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (ByteArray.emptyWithCapacity 32) 7) n) (n * 0x9E3779B97F4A7C15)) 7

def main : IO Unit := do
  let l : Leader.Limits := ⟨0xFFFFFFFFFFFFFFFF / 2, 0xFFFFFFFFFFFFFFFF / 2, 0xFFFFFFFFFFFFFFFF / 2⟩
  let mut t := Leader.Tracker.empty
  let t0 ← IO.monoMsNow
  for i in [0:40000] do
    let a := keyOf (2 * i).toUInt64
    let b := keyOf (2 * i + 1).toUInt64
    let (next, _) := t.add l 1000 0 #[a, b]
    t := next
  let t1 ← IO.monoMsNow
  IO.println s!"accounts {t.accounts.size}, units {t.total}"
  IO.println (if t1 - t0 < 3000 then "in place" else "TOO SLOW: the tracker's arrays are being copied")
