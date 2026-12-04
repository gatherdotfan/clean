import Sys

/-! The two clocks. `monoMs` only moves forward and starts far above zero, so that `now - window` never
wraps below zero for any window the client uses (the longest, a repair peer remembered for 21 minutes,
1,280,000 ms), even on a machine booted a minute ago; `nowMs` and `wallUs` are the wall clock, a time of
day, which is what another machine's clock is compared with. A timeout measured on the wall clock ended at
once when the clock was set back (`leansol quic --listen`: `now - started` wrapped around). -/

def main : IO Unit := do
  let m0 ← Sys.monoMs
  IO.println s!"monoMs starts above 2^32 ms: {m0 >= 0x100000000}"
  IO.println s!"the longest window taken from it does not wrap: {m0 - 1280000 < m0}"
  -- (it only moves forward)
  let mut last := m0
  let mut backward := false
  for _ in [0:100000] do
    let m ← Sys.monoMs
    if m < last then
      backward := true
    last := m
  IO.println s!"monoMs never went back in 100,000 readings: {!backward}"
  IO.sleep 50
  let m1 ← Sys.monoMs
  IO.println s!"a 50 ms sleep takes 50 ms or more on it: {m1 - m0 >= 50}"
  -- the wall clock: a time of day (after 2020-01-01), the same in both units, and not the monotonic clock
  let wall ← Sys.nowMs
  let wallUs ← Sys.wallUs
  IO.println s!"nowMs is a time of day: {wall > 1577836800000}"
  IO.println s!"wallUs agrees with nowMs to a second: {(if wallUs / 1000 >= wall then wallUs / 1000 - wall else wall - wallUs / 1000) < 1000}"
  IO.println s!"the two clocks differ: {wall != (← Sys.monoMs)}"
