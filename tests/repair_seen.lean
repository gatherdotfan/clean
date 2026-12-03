import Solana.Repair

/-! The repair server's tables of pings (`Repair.Seen`): bounded, one entry for each key, and never
emptied all at once. -/

def key (k : Nat) : ByteArray := Sha256.hash s!"sender {k}".toUTF8

def main : IO Unit := do
  -- one key noted again: its entry moves, the table does not grow
  let t := ((Repair.Seen.empty.note (key 1) 100 0 8).note (key 2) 200 0 8).note (key 1) 300 0 8
  IO.println s!"two keys, one noted twice: {t.keys.size} entries; times {t.time (key 1)} and {t.time (key 2)}; an unknown key: {t.time (key 3)}"
  -- a full table of 8: those older than the cut give way first
  let mut f := Repair.Seen.empty
  for k in [0:8] do
    f := f.note (key k) (1000 + 100 * k).toUInt64 0 8
  let g := f.note (key 100) 2000 1300 8
  IO.println s!"8 noted at 1000 to 1700, then one more with 1300 as the cut: {g.keys.size} entries; the oldest kept: {g.time (key 0) == 0 && g.time (key 2) == 0 && g.time (key 3) == 1300}; the new one: {g.time (key 100)}"
  -- and if none is older than the cut, the older half
  let h := f.note (key 100) 2000 0 8
  IO.println s!"with none older than the cut: {h.keys.size} entries; the older half gone: {h.time (key 3) == 0 && h.time (key 4) == 1400}; the new one: {h.time (key 100)}"
  -- many new keys: the table stays within its bound, and the newest are always there
  let mut m := Repair.Seen.empty
  for k in [0:1000] do
    m := m.note (key k) k.toUInt64 0 256
  IO.println s!"1,000 new keys into 256: {m.keys.size} entries, the last one in: {m.time (key 999) == 999}"
  let s := m.since 900
  IO.println s!"those from 900 on: {s.keys.size}"
