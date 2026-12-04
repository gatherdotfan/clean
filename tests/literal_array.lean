/-! An array literal of number literals takes its element type as official Lean elaborates it: the
elements share one type to be found, which the first element with a type of its own gives the others,
wherever it stands (`#[5, (7 : UInt64)]`); and a `let` of such an array with no type waits, as a `let` of
number literals does (tests/literal_type), for a use that fixes it: an argument, the result, an element
pushed or set, or what a `for` over it does with an element. Indexing it makes it an array of Nats there,
and nothing fixing it leaves it one. leanc gave every element the type of the first. -/

def takes8 (x : UInt8) : UInt8 := x
def takes64 (x : UInt64) : UInt64 := x
def arr8 (x : Array UInt8) : Array UInt8 := x
def arr64 (x : Array UInt64) : Array UInt64 := x

def showN (a : Array Nat) : String := Id.run do
  let mut s := ""
  for x in a do
    s := s ++ toString x ++ ","
  return s

def show8 (a : Array UInt8) : String := Id.run do
  let mut s := ""
  for x in a do
    s := s ++ toString x ++ ","
  return s

def show64 (a : Array UInt64) : String := Id.run do
  let mut s := ""
  for x in a do
    s := s ++ toString x ++ ","
  return s

/-- Fixed by the result type, in a term-level `let`: 256 is a UInt8's 0. -/
def wrapped : Array UInt8 :=
  let a := #[1, 256]
  a

def main : IO Unit := do
  -- within the literal: a later element's type is the earlier ones' too, a `let` of literals's included
  let a1 := 5
  let xs1 := #[a1, (7 : UInt64)]
  IO.println s!"#[a, (7 : UInt64)]: {show64 xs1}, xs[0]! - 6 = {takes64 (xs1[0]! - 6)}, a - 6 = {a1 - 6}"
  let xs2 := #[5, (7 : UInt64)]
  IO.println s!"#[5, (7 : UInt64)]: {show64 xs2}, xs[0]! - 6 = {xs2[0]! - 6}"
  let a3 := 300
  let xs3 := #[(1 : UInt8), a3]
  IO.println s!"#[(1 : UInt8), a] with a := 300: {show8 xs3}"
  let a4 := 5
  let b4 := a4 + 1
  let xs4 := #[b4, a4, (255 : UInt8) + 2]
  IO.println s!"#[b, a, (255 : UInt8) + 2]: {show8 xs4}"
  -- a later use: an argument, an element pushed or set
  let a5 := 300
  let xs5 := #[a5, 6]
  IO.println s!"an argument (Array UInt8): {show8 (arr8 xs5)}, a = {a5 + 0}"
  let xs6 := #[1, 2]
  IO.println s!"#[1, 2] as an Array UInt8: {show8 (arr8 xs6)}"
  let xs7 := #[0 - 1]
  IO.println s!"#[0 - 1] as an Array UInt64: {show64 (arr64 xs7)}"
  let xs8 := #[-1]
  IO.println s!"#[-1] as an Array UInt64: {show64 (arr64 xs8)}"
  let a9 := 5
  let xs9 := #[a9, 6]
  IO.println s!"push (7 : UInt64): {show64 (xs9.push (7 : UInt64))}, a - 6 = {a9 - 6}"
  let a10 := 5
  let mut xs10 := #[a10]
  xs10 := xs10.push (7 : UInt64)
  IO.println s!"let mut, pushed (7 : UInt64): {show64 xs10}, xs[0]! - 6 = {xs10[0]! - 6}"
  let mut xs11 := #[1]
  xs11 := xs11.push 300
  IO.println s!"let mut, pushed 300, then an Array UInt8: {show8 xs11}"
  let xs12 := #[1, 2]
  let x12 : UInt64 := 0 - 1
  let ys12 := xs12.set! 0 x12
  IO.println s!"set! 0 (a UInt64): ys[1]! - 3 = {ys12[1]! - 3}, {show64 xs12}"
  let xs13 := #[1, 2]
  let n13 : UInt64 := 3
  IO.println s!"push (n : UInt64): {show64 (xs13.push n13)}, size {xs13.size}"
  let a14 := 7
  let xs14 := #[a14, a14 * 40]
  let ys14 := xs14.push (1 : UInt8)
  IO.println s!"#[a, a * 40] pushed (1 : UInt8): {show8 ys14}, a * 40 = {a14 * 40}"
  let a15 := 5
  let xs15 := #[a15]
  IO.println s!"#[a] as an Array UInt8: {show8 xs15}, a - 6 = {a15 - 6}"
  let xs16 := #[1, 300]
  let ys16 := xs16
  IO.println s!"a let of it as an Array UInt8: {show8 ys16}"
  IO.println s!"the result type: {show8 wrapped}"
  -- a `for` over it: what the body does with an element fixes it
  let xs17 := #[1, 2]
  for x in xs17 do
    IO.println s!"for, takes64 (x - 3): {takes64 (x - 3)}"
  -- nothing fixes it, or an index does first: Nats
  let xs18 := #[1, 2]
  IO.println s!"indexed first: xs[0]! - 6 = {xs18[0]! - 6}, {showN xs18}"
  let a19 := 5
  let xs19 := #[a19, 2]
  IO.println s!"unfixed: a - 6 = {a19 - 6}, size {xs19.size}"
  let xs20 := #[1, 2]
  if xs20.isEmpty then IO.println "empty" else IO.println s!"isEmpty, then an Array UInt8: {show8 xs20}"
