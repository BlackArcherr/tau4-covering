import Tau4Covering.NineFormula
import Std.Tactic.BVDecide.LRAT.Parser
import Std.Tactic.BVDecide.LRAT.Checker

open Tau4Covering.Nine Std.Tactic.BVDecide

/-- Write one normalized case in DIMACS, or verify its binary LRAT refutation. -/
def main (args : List String) : IO UInt32 := do
  let [mode, rank, file] := args | throw (IO.userError "usage: check-nine.lean (dimacs|check) (3|4) path")
  let some p := rank.toNat? | throw (IO.userError "expected case 3 or 4")
  unless p=3 || p=4 do throw (IO.userError "expected case 3 or 4")
  let cnf := encode (raw p)
  if mode="dimacs" then
    IO.FS.writeFile file cnf.dimacs
    IO.println s!"wrote case {p}, {cnf.clauses.size} clauses"
    return 0
  unless mode="check" do throw (IO.userError "expected dimacs or check")
  let input ← IO.FS.readBinFile file
  let cert ← IO.ofExcept (LRAT.parseLRATProof input)
  unless LRAT.check cert cnf do
    IO.eprintln s!"rejected case {p}"
    return 1
  IO.println s!"accepted case {p}, {cnf.clauses.size} clauses, {cert.size} LRAT actions"
  return 0
