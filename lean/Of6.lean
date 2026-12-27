import Stay6
import Ant.Box6Def

/-!
# 6×6: everything except the 1,536 computed parts

`AllParts6` says that all parts of the 6×6 computation hold. This file proves, without computing them:

* `langton_6x6_of_parts`: if `AllParts6` holds, every configuration in which the ant and all black
  cells fit inside a 6×6 square is on the highway after 500,148 moves.
* `langton_6x6_sharp`: that number can't be lowered. This doesn't need `AllParts6`.

`Box6.lean` puts the parts in and has the theorem without the condition.

Only the first exits are computed: 6 × 2^36 = 412,316,860,416 states, in 1,536 parts.
All of them except one are on the highway at most 449,280 moves after the exit, and the exit comes
after at most 164 moves. The exception, `slowest6`, needs 500,146 moves after the exit. Three moves
before that exit the ant was outside the square, so no start in the square takes more than two moves
to get there.

Kenichi Osaki found the slowest start, by a GPU search
(https://github.com/To-marigi/langtons-ant-highway, `box6_all`).
-/

open Std

namespace Ant

theorem stay6 (x : Nat) (hx : x < 6) : columnLeaves 6 164 x = true := by
  match x, hx with
  | 0, _ => exact stay6_0
  | 1, _ => exact stay6_1
  | 2, _ => exact stay6_2
  | 3, _ => exact stay6_3
  | 4, _ => exact stay6_4
  | 5, _ => exact stay6_5
  | x + 6, h => exact absurd h (by omega)

/-- All 1,536 parts of the 6×6 computation. Part number `n` is column `n / 256`, part `n % 256`. -/
def AllParts6 : Prop := ∀ c p, c < 6 → p < 256 → Part6 c p

/-- The slowest exit state: ant above column 2. -/
def slowest6 : IState := Fast.slowState 6 2 48614093259

theorem slowest6_check : checkBy 500146 5000 slowest6 = true := by native_decide

/-- Three moves before this exit the ant was outside the square. -/
theorem slowest6_back : (iback 3 slowest6).pos.2 < 0 ∨ 6 ≤ (iback 3 slowest6).pos.2 ∨
    (iback 3 slowest6).pos.1 < 0 ∨ 6 ≤ (iback 3 slowest6).pos.1 := by native_decide

theorem box6_of_parts (parts6 : AllParts6) (s : State) (x0 y0 : Int) (hant : InBox 6 x0 y0 s.pos)
    (hblack : ∀ q, s.board q = true → InBox 6 x0 y0 q) : HighwayBy 500148 s := by
  refine highwayBy_of_exits 6 500148 (fun s n hin he => ?_) s x0 y0 hant hblack
  have cover : ∀ c, c < 6 → ∀ k, k < 2 ^ (6 * 6) →
      ∃ m n, m ≤ k ∧ k < m + n ∧ Fast.checkExitsBy 4320 6 c (leftOut6 c) m n = true := by
    intro c hc k hk
    have hk' : k < 2 ^ 36 := hk
    exact ⟨k / 2 ^ 28 * 2 ^ 28, 2 ^ 28, by omega, by omega, parts6 c _ hc (by omega)⟩
  rcases Fast.exits_of_checkExitsBy 4320 6 (by decide) leftOut6 cover _ he with h | h
  · -- every other exit state: at most 164 moves inside, then at most 449,280
    have hn : n ≤ 164 := by
      by_cases h0 : n = 0
      · omega
      · obtain ⟨k, hk, hout⟩ := exit_within_of stay6 s (hin 0 (by omega))
        have : n ≤ k := Nat.le_of_not_lt fun hlt => hout (hin k hlt)
        omega
    exact h.of_run.mono (by omega)
  · obtain ⟨c, hc, hx, hcoded⟩ := h
    have hc2 : c = 2 := by
      apply Classical.byContradiction
      intro h0
      simp only [leftOut6, ite_eq_right h0] at hx
      exact absurd hx (by decide)
    subst hc2
    have hstate : slowest6.toState = run s n := hcoded.toState
    have hby : HighwayBy 500146 (run s n) := by
      rw [← hstate]; exact checkBy_sound _ _ _ slowest6_check
    refine hby.of_run.mono ?_
    -- three moves before this exit the ant was outside
    have hn : n < 3 := by
      apply Nat.lt_of_not_le
      intro h3
      have hrun : run (run s (n - 3)) 3 = run s n := by rw [← run_add]; congr 1; omega
      have hb : run s (n - 3) = (iback 3 slowest6).toState := by
        rw [iback_toState, hstate, ← hrun, back_run]
      have hbox := hin (n - 3) (by omega)
      rw [hb] at hbox
      have hout := slowest6_back
      simp only [InBox, IState.toState] at hbox
      omega
    omega

/-- **6×6, if all parts hold.** If the ant and every black cell lie in one 6×6 square, then after at
most 500,148 moves the ant runs the standard period-104 highway. -/
theorem langton_6x6_of_parts (parts6 : AllParts6) (s : State) (x0 y0 : Int)
    (hant : InBox 6 x0 y0 s.pos) (hblack : ∀ q, s.board q = true → InBox 6 x0 y0 q) :
    ∃ v, Diagonal v ∧ HighwayFrom s 500148 104 v :=
  (box6_of_parts parts6 s x0 y0 hant hblack).bound

/-! ## The bound is sharp

The slowest start, found by Kenichi Osaki. The ant is on the white cell `A`, facing north (y up):
```
. . # . # #
. . . # # #
. . . . # #
# . # . . .
. # . . . #
# . A . . #
```
-/

def worst6Cells : List Point :=
  [(0, 0), (0, 2), (1, 1), (2, 2), (2, 5), (3, 4), (4, 3), (4, 4), (4, 5),
   (5, 0), (5, 1), (5, 3), (5, 4), (5, 5)]

def worst6 : State := { board := fun q => decide (q ∈ worst6Cells), pos := (2, 0), dir := .N }

def worst6I : IState := { black := HashSet.ofList worst6Cells, pos := (2, 0), dir := .N }

theorem worst6I_toState : worst6I.toState = worst6 := by
  apply State.ext'
  · funext q
    simp only [IState.toState, worst6I, worst6, HashSet.contains_ofList, List.contains_eq_mem]
  · rfl
  · rfl

theorem worst6I_check : checkBy 500148 5000 worst6I = true := by native_decide

theorem worst6I_dirs : (irun (500147 + 104) worst6I).dir ≠ (irun 500147 worst6I).dir := by
  native_decide

theorem worst6_fits : InBox 6 0 0 worst6.pos ∧ ∀ q, worst6.board q = true → InBox 6 0 0 q := by
  refine ⟨by simp only [InBox, worst6]; decide, fun q hq => ?_⟩
  have h : ∀ q, q ∈ worst6Cells → 0 ≤ q.1 ∧ q.1 < 0 + ((6 : Nat) : Int) ∧ 0 ≤ q.2 ∧
      q.2 < 0 + ((6 : Nat) : Int) := by decide
  exact h q (of_decide_eq_true hq)

/-- **The bound 500,148 is sharp.** One configuration that fits in a 6×6 square is not on a periodic
highway of any period after 500,147 moves. -/
theorem langton_6x6_sharp :
    ∃ s : State, (∃ x0 y0, InBox 6 x0 y0 s.pos ∧ ∀ q, s.board q = true → InBox 6 x0 y0 q) ∧
      ∀ P v, 0 < P → ¬ HighwayFrom s 500147 P v := by
  refine ⟨worst6, ⟨0, 0, worst6_fits⟩, fun P v hP => ?_⟩
  have hby : HighwayBy 500148 worst6 := by
    rw [← worst6I_toState]; exact checkBy_sound _ _ _ worst6I_check
  obtain ⟨u, -, hb⟩ := hby.bound
  refine not_highway_of_dirs hb (by decide) ?_ P v hP
  rw [← worst6I_toState]
  exact dirs_toState worst6I_dirs

end Ant
