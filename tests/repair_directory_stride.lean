import FollowTile

def directoryCycle (count : Nat) : Nat := Id.run do
  let stride := Follow.repairStride count
  let mut at_ : UInt64 := 0
  for i in [0:count] do
    at_ := (at_ + stride) % count.toUInt64
    if at_ == 0 then return i + 1
  return 0

def main : IO Unit := do
  let counts : Array Nat := #[61, 122, 67, 4087, 8174, 32768]
  for count in counts do
    IO.println s!"{count} rows: stride {Follow.repairStride count}, cycle {directoryCycle count}"
