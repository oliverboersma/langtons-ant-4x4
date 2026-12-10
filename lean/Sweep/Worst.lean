import Ant.Checker

/-!
# The slowest 4×4 configuration

Ant at the origin facing north on a white cell, seven black cells (y up):
```
# . # .
. # # #
. . # .
# . A .
```
It is on the highway after 152,597 moves (`Box4.lean`), but not after 152,596: the heading
after 152,700 moves differs from the heading after 152,596.
Trust: `native_decide` for that one simulation.
-/

open Std

namespace Ant

def worstCells : List Point := [(-2, 0), (0, 1), (-1, 2), (0, 2), (1, 2), (-2, 3), (0, 3)]

def worst : State := { board := fun q => decide (q ∈ worstCells), pos := (0, 0), dir := .N }

def worstI : IState := { black := HashSet.ofList worstCells, pos := (0, 0), dir := .N }

theorem worstI_toState : worstI.toState = worst := by
  apply State.ext'
  · funext q
    simp only [IState.toState, worstI, worst, HashSet.contains_ofList, List.contains_eq_mem]
  · rfl
  · rfl

theorem worstI_dirs : (irun 152700 worstI).dir ≠ (irun 152596 worstI).dir := by native_decide

theorem IState.dir_toState (c : IState) : c.toState.dir = c.dir := rfl

theorem worst_dirs : (run worst 152700).dir ≠ (run worst 152596).dir := by
  rw [← worstI_toState, ← irun_toState, ← irun_toState, IState.dir_toState, IState.dir_toState]
  exact worstI_dirs

theorem worst_fits : InSquare (-2) 0 worst.pos ∧ ∀ q, worst.board q = true → InSquare (-2) 0 q := by
  refine ⟨by simp only [InSquare, worst]; decide, fun q hq => ?_⟩
  simp only [worst, worstCells, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hq
  simp only [InSquare]
  rcases hq with h | h | h | h | h | h | h <;> subst h <;> decide

end Ant
