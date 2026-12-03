import Solana.Tip

/-! The newest slot a follow tile goes by (`Tip.Leaders`). A follow tile drops shreds 48 slots or more
below it. It was the highest slot any leader signed a shred for, so a leader signing a shred for one of
its own slots far ahead moved it there, and the tile then dropped the shreds of the chain as it is. Now
each leader counts once, and the tile goes by the second leader's newest slot. When there is a schedule,
only a slot's scheduled leader counts: signers found only in gossip do not, as identities cost nothing. -/

def key (n : Nat) : ByteArray := ((ByteArray.empty.push n.toUInt8).push 7).push 7

/-- Shreds signed by leaders `ls[i]` for slots `ss[i]`, in turn; the newest slot after each, and whether a
shred of `probe` would still be taken then (it is if `probe + 48 > newest`). -/
def play (name : String) (ls : Array Nat) (ss : Array UInt64) (probe : UInt64) : IO Unit := do
  let mut l := Tip.Leaders.none
  let mut line := s!"{name}:"
  for h : i in [0:ls.size] do
    l := l.add (key (ls[i]'h.upper)) (if hs : i < ss.size then ss[i] else 0)
    line := line ++ s!" {l.newest}"
  IO.println s!"{line} · a shred of {probe} {if probe + 48 > l.newest then "taken" else "dropped"}"

/-- As `play`, through `Leaders.take`: `sched[i]` says whether the schedule names `ls[i]` for `ss[i]`, and
`hasSchedule` whether there is a schedule. -/
def playTaken (name : String) (ls : Array Nat) (ss : Array UInt64) (sched : Array Bool) (hasSchedule : Bool)
    (probe : UInt64) : IO Unit := do
  let mut l := Tip.Leaders.none
  let mut line := s!"{name}:"
  for h : i in [0:ls.size] do
    l := l.take (key (ls[i]'h.upper)) (if hs : i < ss.size then ss[i] else 0)
      (if hs : i < sched.size then sched[i] else false) hasSchedule
    line := line ++ s!" {l.newest}"
  IO.println s!"{line} · a shred of {probe} {if probe + 48 > l.newest then "taken" else "dropped"}"

def main : IO Unit := do
  -- leaders in turn, four slots each: the newest follows the chain
  play "in turn" #[1, 1, 2, 2, 3, 3] #[100, 101, 104, 105, 108, 109] 90
  -- one leader signs a shred for a slot of its own far ahead: the newest stays with the chain
  play "one far ahead" #[1, 2, 3, 9, 1, 2] #[100, 104, 108, 900000, 101, 105] 106
  -- the same leader signs many slots far ahead: it still counts once
  play "many far ahead" #[1, 9, 9, 9, 2, 3] #[100, 900000, 900004, 900008, 104, 108] 106
  -- the old rule, for comparison, would have gone by 900000 and dropped the shred of 106
  -- a single leader (a cluster where only one validator leads): its newest slot
  play "one leader" #[1, 1, 1] #[50, 51, 52] 10
  -- a slot already seen of a leader, lower than its newest: nothing moves
  play "lower again" #[1, 2, 1] #[100, 104, 90] 60
  -- a late shred, well below the chain, is still dropped
  play "late shred" #[1, 2, 3] #[200, 204, 208] 100
  -- with a schedule: two signers it does not name (found in gossip), far ahead, do not move it
  playTaken "two unscheduled, schedule" #[1, 2, 3, 98, 99, 1] #[100, 104, 108, 900000, 900004, 101] #[true, true, true, false, false, true] true 106
  -- without a schedule every signer counts, as there is nothing better to go by (two of them can move it)
  playTaken "two unscheduled, no schedule" #[1, 2, 3, 98, 99] #[100, 104, 108, 900000, 900004] #[false, false, false, false, false] false 106
  -- with a schedule, scheduled leaders in turn: as before
  playTaken "scheduled in turn" #[1, 2, 3] #[100, 104, 108] #[true, true, true] true 90
  -- more than eight leaders: the eight newest are kept, and the newest still follows the chain
  play "ten leaders" #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] #[10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 900000] 60
