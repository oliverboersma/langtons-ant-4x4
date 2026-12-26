import Ant.Near

/-! Timing harness for `Ant/Near.lean` (not part of the proof).

`nearbench radius squares bound first count` runs `checkTops` for all starts with at most `squares`
black cells within `radius` of the ant, whose largest cell number is in the given range. -/

def main (args : List String) : IO UInt32 := do
  let [r, k, B, m, n] := args.map (·.toNat!)
    | IO.println "usage: nearbench radius squares bound first count"; return 2
  if hr : r ≤ 100 then
    let c : Ant.Near.Par := ⟨r, B, B / 104, 6000, hr, Nat.mul_div_le B 104⟩
    let t0 ← IO.monoMsNow
    let ok := Ant.Near.checkTops c (k - 1) m n
    IO.println s!"radius={r} squares={k} bound={B} first={m} count={n}: {ok}"
    IO.println s!"{(← IO.monoMsNow) - t0} ms"
    return if ok then 0 else 1
  else return 2
