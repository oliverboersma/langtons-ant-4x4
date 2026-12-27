import Ant.FastDef

/-! Timing harness for the fast checker (not part of the proof).

`fastbench N column first count` runs the checker on that range of colourings, with the move limit of
the 5×5 proof for N ≤ 5 and of the 6×6 proof for larger N. -/

def main (args : List String) : IO UInt32 := do
  let [N, c, m, n] := args.map (·.toNat!) | IO.println "usage: fastbench N column first count"; return 2
  let t0 ← IO.monoMsNow
  let r := if N ≤ 5 then 3270 else 4320
  let ok := Ant.Fast.checkExitsBy r N c (2 ^ (N * N)) m n
  IO.println s!"N={N} column={c} first={m} count={n} all on the highway within {104 * r} moves: {ok}"
  IO.println s!"{(← IO.monoMsNow) - t0} ms"
  return if ok then 0 else 1
