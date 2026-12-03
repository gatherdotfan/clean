/-! A `let` of number literals with no type takes its type from a later use, as official Lean elaborates it:
the literal's type is left open (a metavariable) until something fixes it, and is Nat only if nothing
does. So `let start := 3 * 8192` is a UInt64 when `start` is later passed where a UInt64 is expected, and
its arithmetic wraps as UInt64's does. leanc did this only within one expression, and read such a `let`
as a Nat (tests/epochschedule did not compile). -/

def takes8 (x : UInt8) : UInt8 := x
def takes16 (x : UInt16) : UInt16 := x
def takes32 (x : UInt32) : UInt32 := x
def takes64 (x : UInt64) : UInt64 := x
def takesNat (x : Nat) : Nat := x

/-- A term-level `let`, fixed by the addition with a UInt8. -/
def termLet (b : UInt8) : UInt8 :=
  let k := 200 + 100
  b + k

/-- Fixed by the function's result type. -/
def allOnes : UInt64 :=
  let k := 0 - 1
  k

def main : IO Unit := do
  -- the case from tests/epochschedule: a later argument makes it a UInt64
  let start := 3 * 8192
  IO.println s!"3 * 8192 by a UInt64 argument: {takes64 (start + 5)}, {start - 5}"
  -- the arithmetic is the type's: wrapping, truncating subtraction or not, shifts modulo the width
  let a := 300 * 1
  IO.println s!"300 * 1 as a UInt8: {takes8 a}"
  let b := 255 + 1
  IO.println s!"255 + 1 as a UInt8: {takes8 b}"
  let c := 0 - 1
  IO.println s!"0 - 1 as a UInt16: {takes16 c}"
  let c' := 0 - 1
  IO.println s!"0 - 1 as a Nat: {takesNat c'}"
  -- a shift is not like the others: a side of known type gives the other its type, here 40 a UInt32's
  -- (shifting by 40 % 32) or a UInt64's; two number literals are Nats there and then
  let sh := 40
  let one : UInt32 := 1
  IO.println s!"1 <<< 40 by a UInt32: {takes32 (one <<< sh)}"
  let sh' := 40
  let one' : UInt64 := 1
  IO.println s!"1 <<< 40 by a UInt64: {takes64 (one' <<< sh')}"
  let wide := 1 <<< 40
  IO.println s!"1 <<< 40 of two literals, a Nat: {wide}, {(1 <<< 40) + 1}"
  let f := 0x8000_0000_0000_0000 * 2 + 7
  IO.println s!"2^63 * 2 + 7 as a UInt64: {takes64 f}"
  let g := 70000 / 3 % 1000 ^^^ 5
  IO.println s!"70000 / 3 % 1000 ^^^ 5 as a UInt16: {takes16 g}, as a Nat: {takesNat (70000 / 3 % 1000 ^^^ 5)}"
  -- `-` and `~~~`, which a Nat does not have
  let neg := -5
  let inv := ~~~5
  IO.println s!"-5 as a UInt32: {takes32 neg}; ~~~5 as a UInt8: {takes8 inv}"
  -- printed before the use that fixes it: printed as that type
  let h := 70000
  IO.println s!"printed first: {h}; then given as a UInt16: {takes16 h}"
  -- through another such `let`
  let i := 2
  let j := i * 150
  IO.println s!"through another let, as a UInt8: {takes8 (j + 1)}, and the first: {i}"
  -- by the other side of an operation, on either side
  let y : UInt32 := 7
  let k := 0 - 5
  IO.println s!"0 - 5 added to a UInt32: {k + y}, {y + k}"
  let lim := 65536 + 997
  let x : UInt16 := 998
  IO.println s!"compared with a UInt16: {if x < lim then "below" else "not below"}"
  let m1 := 300
  IO.println s!"min with a UInt8: {min m1 (100 : UInt8)}"
  -- a `let mut`, by an update
  let mut acc := 0
  for n in [0:5] do
    acc := acc + n.toUInt8 * 100
  IO.println s!"a let mut fixed by its updates, as a UInt8: {acc}"
  -- nothing fixes it: a Nat
  let big := 0xFFFF_FFFF_FFFF_FFFF
  IO.println s!"left alone, a Nat: {big}, {big / 2 + 1}"
  IO.println s!"in a term: {termLet 1}; by a result type: {allOnes}"
