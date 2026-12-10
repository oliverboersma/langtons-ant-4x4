import Ant.Checker
open Ant

/-- Run the per-case check on the first 2^n colourings for ant cell `a`, and time it. -/
def main (args : List String) : IO Unit := do
  let a := args[0]!.toNat!
  let n := args[1]!.toNat!
  let t0 ← IO.monoMsNow
  let ok := allLists n fun bs => checkCase (initI a (bs ++ List.replicate (16 - n) false))
  IO.println s!"ant {a}, 2^{n} colourings: ok={ok} time={(← IO.monoMsNow) - t0}ms"
