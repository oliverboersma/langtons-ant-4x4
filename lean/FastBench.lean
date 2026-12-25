import Ant.FastDef

/-! Timing harness for the fast checker (not part of the proof).

`fastbench N column first count` runs `checkExits` on that range of colourings. -/

def main (args : List String) : IO UInt32 := do
  let [N, c, m, n] := args.map (·.toNat!) | IO.println "usage: fastbench N column first count"; return 2
  let t0 ← IO.monoMsNow
  let ok := Ant.Fast.checkExits N c (2 ^ (N * N)) m n
  IO.println s!"N={N} column={c} first={m} count={n} all on the highway within {Ant.Fast.LIMIT} moves: {ok}"
  IO.println s!"{(← IO.monoMsNow) - t0} ms"
  return if ok then 0 else 1
