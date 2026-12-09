import Asking

/-! Which fetcher of `replay --live` is asked for which missing block, and when (`client/Asking.lean`).

Three fetchers, slots wanted from 101 up:
- each fetcher holds at most two slots, lowest first, and a slot is in no two hands;
- what a fetcher reports frees its room; a slot it could not get waits out its backoff, unless the chain
  needs it next, and then goes to another fetcher than the last;
- a slot in a hand for 30 s is taken to be lost; a fetcher that is gone gets nothing more;
- reports are 16 bytes, read whole however many come at once;
- a slot 4096 after another, in the same place, starts its count of asks afresh (its first failure waits
  1 s, not the other's 30 s); a fetcher that held a slot too long and reports it late does not take it out
  of the hand of the fetcher asked for it since;
- a fetcher that has ended with its room full (it reports nothing more, and is never written to again) gives
  its slots to the others at once, and a late report of it does not give it room again;
- a fetcher that is still there but reports nothing (stuck) holds its slots for `lostAfter` at most: then they
  are asked of the others, and it is given nothing more until it reports; once it does, it has room again. -/

def shown (sends : Array (UInt64 × Nat)) : String := Id.run do
  let mut s := ""
  for p in sends do
    s := s ++ s!" {p.1}→f{p.2}"
  return if s == "" then " (none)" else s

def loads (a : Asking) : String := Id.run do
  let mut s := ""
  for k in [0:a.fetchers] do
    s := s ++ s!" {a.loadOf k}"
  return s

def reports (xs : Array (UInt64 × Nat × UInt64)) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for x in xs do
    b := b ++ Asking.report x.1 x.2.1 x.2.2
  return b

def wantedFrom (first count : Nat) : Array UInt64 := Id.run do
  let mut out : Array UInt64 := Array.emptyWithCapacity count
  for i in [0:count] do
    out := out.push (first + i).toUInt64
  return out

def main : IO Unit := do
  let wanted := wantedFrom 101 20
  -- 1. room for six: 101 to 106, each to its turn's fetcher (slot % 3), or the next with room
  let (s1, a1) := (Asking.create 3).pick wanted 0 1000
  IO.println s!"first round:{shown s1}"
  IO.println s!"  load:{loads a1}, busy {a1.busy}"
  -- 2. nothing more while all hold two, and nothing given twice
  let (s2, a2) := a1.pick wanted 0 1100
  IO.println s!"again at once:{shown s2}"
  -- 3. 101 not got, 102 fetched, 103 already there: room for three; 101 waits out its backoff (1 s)
  let a3 := a2.took (reports #[(101, 2, Asking.fetchedNot), (102, 0, Asking.fetchedNow), (103, 1, Asking.fetchedAlready)]) 2000
  IO.println s!"after reports: load{loads a3}, busy {a3.busy}"
  let wanted3 : Array UInt64 := #[101, 104, 105, 106, 107, 108, 109, 110]
  let (s3, a4) := a3.pick wanted3 0 2100
  IO.println s!"101 waits its backoff:{shown s3}"
  -- 4. the chain needs 101 next: asked at once, of another fetcher than the one that could not get it (f2)
  let a5 := a4.took (reports #[(105, 0, Asking.fetchedNow)]) 2200
  let (s4, a6) := a5.pick wanted3 101 2200
  IO.println s!"101 needed next:{shown s4}"
  -- 5. backoff: 1, 2, 4, 8, 16, then 30 s
  IO.println s!"backoff (ms) after 1 to 7 tries: {Asking.backoff 1} {Asking.backoff 2} {Asking.backoff 3} {Asking.backoff 4} {Asking.backoff 5} {Asking.backoff 6} {Asking.backoff 7}"
  -- 6. a slot in a hand for 30 s is lost, and asked again; meanwhile every fetcher's room is used
  let freed := a6.took (reports #[(104, 2, Asking.fetchedNow), (106, 1, Asking.fetchedNow)]) 3000
  let (s5, _) := freed.pick #[101, 107, 108, 109, 110, 111] 0 3000
  IO.println s!"room again:{shown s5}"
  let (s6, _) := freed.pick #[101, 107, 108, 109, 110, 111] 0 (2200 + 30000)
  let mut again : Array (UInt64 × Nat) := Array.emptyWithCapacity 1
  for x in s6 do
    if x.1 == 101 then
      again := again.push x
  IO.println s!"30 s later, 101 lost:{shown again} (held since 2200)"
  -- 7. a fetcher that is gone gets nothing more, and the slot it was given is in no hand
  let g := (Asking.create 2).gone 0 0
  let (s7, g1) := g.pick (wantedFrom 201 6) 0 5000
  IO.println s!"fetcher 0 gone:{shown s7}; load{loads g1}, busy {g1.busy}"
  -- 8. many reports at once, and a cut one, are read whole: 300 reports in one buffer
  let mut many : Array (UInt64 × Nat × UInt64) := Array.emptyWithCapacity 300
  for i in [0:300] do
    many := many.push ((1000 + i).toUInt64, (1000 + i) % 3, Asking.fetchedNow)
  let (_, busyAll) := (Asking.create 3).pick (wantedFrom 1000 6) 0 0
  let after := busyAll.took (reports many) 10
  IO.println s!"300 reports taken: load{loads after}, slot 1000 in a hand: {after.flying[1000]'(by decide) == 1000}"
  let cut := (reports #[(7, 1, Asking.fetchedNot)]).extract 0 15
  let same := busyAll.took cut 10
  IO.println s!"a cut report changes nothing: load{loads same}"
  -- 9. slot 5000 asked and not got six times; then 9096 (the same place, 5000 + 4096): its first failure
  -- waits 1 s, not the 30 s of 5000's seventh
  let mut c := Asking.create 3
  let mut t : UInt64 := 0
  for _ in [0:6] do
    let (sent, c1) := c.pick #[5000] 0 t
    for x in sent do
      c := c1.took (reports #[(x.1, x.2, Asking.fetchedNot)]) t
    t := t + 40000
  IO.println s!"5000 asked {c.triesOf 5000} times, waits {c.retryAt[5000 % 4096]'(by decide) - (t - 40000)} ms after the last"
  let (sent9, c9) := c.pick #[9096] 0 t
  let mut d := c9
  for x in sent9 do
    d := c9.took (reports #[(x.1, x.2, Asking.fetchedNot)]) t
  IO.println s!"9096 asked {d.triesOf 9096} time:{shown sent9}; after its first failure it waits {d.retryAt[9096 % 4096]'(by decide) - t} ms"
  -- 10. 300 given to f0, held 30 s, so given to f1; f0's late report leaves it in f1's hand, f1's takes it out
  let (s10, e1) := (Asking.create 2).pick #[300] 0 0
  let (s11, e2) := e1.pick #[300] 0 30000
  let e3 := e2.took (reports #[(300, 0, Asking.fetchedNot)]) 31000
  let (s12, e4) := e3.pick #[300] 0 31000
  let e5 := e4.took (reports #[(300, 1, Asking.fetchedNow)]) 32000
  IO.println s!"300 given:{shown s10}, then held 30 s:{shown s11}; f0 late: in f1's hand {e3.flying[300]'(by decide) == 300}, asked again:{shown s12}; f1's report: in a hand {e5.flying[300]'(by decide) == 300}, load{loads e5}"
  -- 11. two fetchers, both full; f0 ends: nothing is asked while its slots look in hand (as before this was
  -- seen, for ever); once it is seen to have ended (here 1 s in), its two slots go to f1 as it makes room, and f0's late
  -- report changes nothing
  let (s13, f1) := (Asking.create 2).pick #[401, 402, 403, 404] 0 0
  let (s14, _) := f1.pick #[401, 402, 403, 404] 0 60000
  let f2 := f1.ended 0
  let f3 := f2.took (reports #[(403, 1, Asking.fetchedNow)]) 1000
  let (s15, f4) := f3.pick #[401, 402, 404] 0 1000
  let f5 := f4.took (reports #[(402, 0, Asking.fetchedNow)]) 1000
  IO.println s!"401-404 given:{shown s13}; f0 ends, 60 s on: asked{shown s14} (its slots wait out lostAfter, its room never comes back)"
  IO.println s!"  seen ended: {f2.left} of 2 left; f1 reports 403:{shown s15}; f0's late report: load{loads f5}, f0 gone {f5.isGone 0}"
  -- 12. two fetchers, both full; f0 is stuck (it is there, and reports nothing): its slots wait out lostAfter, then
  -- go to f1 as f1 makes room, f0 being given nothing; f0's late reports give it room again
  let (s16, g1) := (Asking.create 2).pick #[501, 502, 503, 504] 0 0
  let g2 := g1.took (reports #[(501, 1, Asking.fetchedNow), (503, 1, Asking.fetchedNow)]) 1000
  let (s17, g3) := g2.pick #[502, 504, 505, 506] 0 1000
  let g4 := g3.took (reports #[(505, 1, Asking.fetchedNow), (506, 1, Asking.fetchedNow)]) 2000
  let (s18, g5) := g4.pick #[502, 504, 507, 508] 0 30000
  let g6 := g5.took (reports #[(502, 0, Asking.fetchedNow), (504, 0, Asking.fetchedNow)]) 40000
  let (s19, _) := g6.pick #[509, 510] 0 40000
  IO.println s!"501-504 given:{shown s16}; f0 stuck, f1 reports: asked{shown s17}; 30 s on:{shown s18}"
  IO.println s!"  f0 not given more while stuck: load{loads g5}; f0 reports late: load{loads g6}, asked{shown s19}"
