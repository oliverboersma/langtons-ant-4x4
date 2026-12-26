import Stay6
import Join6.C0
import Join6.C1
import Join6.C2
import Join6.C3
import Join6.C4
import Join6.C5

/-!
# The 6×6 theorem, with the exact bound

Take any configuration of Langton's ant in which the ant and all black cells fit inside some 6×6
square. That is 36 ant cells × 4 headings × 2^36 colourings = 9,895,604,649,984 configurations.

* `langton_6x6`: it eventually builds the standard highway.
* `langton_6x6_bound`: it is on the highway after 500,148 moves.
* `langton_6x6_sharp`: one of them is on no highway of any period after 500,147 moves.

Kenichi Osaki found this result, with the slowest start, by a GPU search
(https://github.com/To-marigi/langtons-ant-highway, `box6_all`). This is a proof of it.

As for 5×5, only the first exits are computed: 6 × 2^36 = 412,316,860,416 states, in 1,536 parts.
All of them except one are on the highway at most 449,280 moves after the exit, and the exit comes
after at most 164 moves. The exception, `slowest6`, needs 500,146 moves after the exit. Three moves
before that exit the ant was outside the square, so no start in the square takes more than two moves
to get there.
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

theorem parts6 (c p : Nat) (hc : c < 6) (hp : p < 256) : Part6 c p := by
  match c, hc with
  | 0, _ => exact column6_0 p hp
  | 1, _ => exact column6_1 p hp
  | 2, _ => exact column6_2 p hp
  | 3, _ => exact column6_3 p hp
  | 4, _ => exact column6_4 p hp
  | 5, _ => exact column6_5 p hp
  | c + 6, h => exact absurd h (by omega)

/-- The slowest exit state: ant above column 2. -/
def slowest6 : IState := Fast.slowState 6 2 48614093259

theorem slowest6_check : checkBy 500146 5000 slowest6 = true := by native_decide

/-- Three moves before this exit the ant was outside the square. -/
theorem slowest6_back : (iback 3 slowest6).pos.2 < 0 ∨ 6 ≤ (iback 3 slowest6).pos.2 ∨
    (iback 3 slowest6).pos.1 < 0 ∨ 6 ≤ (iback 3 slowest6).pos.1 := by native_decide

theorem box6 (s : State) (x0 y0 : Int) (hant : InBox 6 x0 y0 s.pos)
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

/-- **The 6×6 theorem.** If the ant and every black cell lie in one 6×6 square, then from some
time `T` on the ant runs the standard period-104 highway, moving by `v = (±2, ±2)` each period. -/
theorem langton_6x6 (s : State) (x0 y0 : Int) (hant : InBox 6 x0 y0 s.pos)
    (hblack : ∀ q, s.board q = true → InBox 6 x0 y0 q) :
    ∃ T v, Diagonal v ∧ StandardHighwayFrom s T v :=
  (box6 s x0 y0 hant hblack).builds

/-- **Uniform bound.** Every such configuration is on the highway after at most 500,148 moves. -/
theorem langton_6x6_bound (s : State) (x0 y0 : Int) (hant : InBox 6 x0 y0 s.pos)
    (hblack : ∀ q, s.board q = true → InBox 6 x0 y0 q) :
    ∃ v, Diagonal v ∧ HighwayFrom s 500148 104 v :=
  (box6 s x0 y0 hant hblack).bound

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
  obtain ⟨u, -, hb⟩ := langton_6x6_bound worst6 0 0 worst6_fits.1 worst6_fits.2
  refine not_highway_of_dirs hb (by decide) ?_ P v hP
  rw [← worst6I_toState]
  exact dirs_toState worst6I_dirs

end Ant
