import Solana.Snapshot
import Encoding.Hex

/-! Hard forks as a bank sees them (`Snapshot.forksCrossed`, `withForks`, `lastRestart`), against Agave's
`HardForks::get_hash_data` (the forks at a slot above the parent's and up to the bank's own, summed, as 8 bytes
hashed after the rest) and `Bank::update_last_restart_slot` (the last fork at or below the bank's slot). -/

def le64 (v : UInt64) : ByteArray := Wire.putU64 (ByteArray.emptyWithCapacity 8) v

-- forks at 444 (once) and 445 (twice), as the manifest lists them: slot, count
def forks : ByteArray := le64 444 ++ le64 1 ++ le64 445 ++ le64 2

def main : IO Unit := do
  IO.println s!"no forks: {Snapshot.forksCrossed ByteArray.empty 444 445}"
  IO.println s!"parent 444, slot 445 (the fork at the parent is not crossed): {Snapshot.forksCrossed forks 444 445}"
  IO.println s!"parent 443, slot 445 (both crossed): {Snapshot.forksCrossed forks 443 445}"
  IO.println s!"parent 443, slot 444: {Snapshot.forksCrossed forks 443 444}"
  IO.println s!"parent 445, slot 446 (none above the parent): {Snapshot.forksCrossed forks 445 446}"
  IO.println s!"parent 440, slot 443 (none up to the slot): {Snapshot.forksCrossed forks 440 443}"
  let h := Sha256.hash "bank".toUTF8
  IO.println s!"no fork crossed, the hash as it was: {Snapshot.withForks h forks 445 446 == h}"
  IO.println s!"two crossed, hashed again with 2: {Snapshot.withForks h forks 444 445 == Sha256.hash (h ++ le64 2)}"
  IO.println s!"last restart at 443: {Snapshot.lastRestart forks 443}, at 444: {Snapshot.lastRestart forks 444}, at 445: {Snapshot.lastRestart forks 445}, at 900: {Snapshot.lastRestart forks 900}"
  IO.println s!"last restart with no forks: {Snapshot.lastRestart ByteArray.empty 900}"
