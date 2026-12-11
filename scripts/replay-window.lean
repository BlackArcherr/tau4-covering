import Tau4Covering.WindowData

open Tau4Covering.WindowPoly

/-- Run the exact integer checker for an inclusive range of ranks. -/
def main (args : List String) : IO UInt32 := do
  let (lo, hi) ← match args with
    | [] => pure (100,999)
    | [a,b] => match a.toNat?, b.toNat? with
      | some a,some b => pure (a,b)
      | _,_ => throw (IO.userError "expected two natural-number ranks")
    | _ => throw (IO.userError "usage: replay-window.lean [first last]")
  unless 100≤lo && lo≤hi && hi≤999 do
    throw (IO.userError "the supported range is 100 through 999")
  let mut count := 0
  for k in [lo:hi+1] do
    let cells := cellsFor k
    unless checkChain k (47*k/10-k) cells do
      IO.eprintln s!"rejected k={k}"
      return 1
    count := count+cells.length
    IO.println s!"accepted k={k} cells={cells.length}"
  IO.println s!"accepted ranks={hi-lo+1} cells={count}"
  return 0
