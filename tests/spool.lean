import Solana.Spool

/-! The spool's disk (`Spool`). Verified blocks used to be dropped without a word whenever the spool's
disk had 40 GB or less free, so on a small machine none was ever saved. Now the room kept is
`--spool-min-free`, and the follow tiles say once when saving stops and once when it starts again. This
plays a run of free-space readings and prints what is saved and what is said. -/

def gb (n : Nat) : UInt64 := n.toUInt64 * 1000000000

def play (name : String) (minFree : UInt64) (frees : Array UInt64) : IO Unit := do
  IO.println s!"{name} (keeping {Spool.gb minFree} free):"
  let mut state : UInt64 := 0
  for free in frees do
    let (save, change) := Spool.step state free minFree
    let mut line := s!"  {Spool.gb free} free: {if save then "saved" else "not saved"}"
    match change with
    | some now =>
      state := now
      line := line ++ s!" — says: {Spool.says "/spool" (now == 0) free minFree}"
    | none => pure ()
    IO.println line
  IO.println s!"  in the end: {if state == 0 then "saving" else "not saving"}"

def main : IO Unit := do
  -- a mainnet machine with room: always saved, nothing said
  play "large disk" Spool.defaultMinFree #[gb 900, gb 850, gb 41]
  -- the test VM of the local cluster, 30 GB free: by default nothing is saved, and it is said once
  play "small disk, default" Spool.defaultMinFree #[gb 30, gb 30, gb 29]
  -- the same with --spool-min-free 5: saved
  play "small disk, --spool-min-free 5" (gb 5) #[gb 30, gb 29]
  -- the disk fills, then room is made: said when it stops and when it starts again, once each
  play "filling and freed" (gb 5) #[gb 7, gb 6, gb 5, gb 4, gb 4, gb 12, gb 11]
  -- free space that cannot be told (0): not saved, and said why
  play "unknown free space" (gb 5) #[0, gb 9]
