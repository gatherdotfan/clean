import Fmt

/-! How far a snapshot's slot is from the chain's (`Fmt.slotsAgo`), as `leansol snapshot --find` prints it.

On mainnet the finder read the chain at slot 477601304 while a validator announced an incremental snapshot
of slot 477601354, 50 slots newer: `tip - slot` wrapped in 64 bits and it printed
"18,446,744,073,709,551,566 slots ago". A slot past the chain's is now so many slots ahead. -/

def main : IO Unit := do
  IO.println (Fmt.slotsAgo 477601304 477589692)
  IO.println (Fmt.slotsAgo 477601304 477601304)
  IO.println (Fmt.slotsAgo 477601304 477601354)
  IO.println (Fmt.slotsAgo 477601304 477601305)
  IO.println (Fmt.slotsAgo 0xFFFFFFFFFFFFFFFF 0)
  IO.println (Fmt.slotsAgo 0 0xFFFFFFFFFFFFFFFF)
