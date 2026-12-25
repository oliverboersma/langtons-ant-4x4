import Ant.Exact
import Sweep5.C0P0
import Sweep5.C0P1
import Sweep5.C0P2
import Sweep5.C0P3
import Sweep5.C0P4
import Sweep5.C0P5
import Sweep5.C0P6
import Sweep5.C0P7
import Sweep5.C1P0
import Sweep5.C1P1
import Sweep5.C1P2
import Sweep5.C1P3
import Sweep5.C1P4
import Sweep5.C1P5
import Sweep5.C1P6
import Sweep5.C1P7
import Sweep5.C2P0
import Sweep5.C2P1
import Sweep5.C2P2
import Sweep5.C2P3
import Sweep5.C2P4
import Sweep5.C2P5
import Sweep5.C2P6
import Sweep5.C2P7
import Sweep5.C3P0
import Sweep5.C3P1
import Sweep5.C3P2
import Sweep5.C3P3
import Sweep5.C3P4
import Sweep5.C3P5
import Sweep5.C3P6
import Sweep5.C3P7
import Sweep5.C4P0
import Sweep5.C4P1
import Sweep5.C4P2
import Sweep5.C4P3
import Sweep5.C4P4
import Sweep5.C4P5
import Sweep5.C4P6
import Sweep5.C4P7

/-!
# The 5×5 theorem, with the exact bound

Take any configuration of Langton's ant in which the ant and all black cells fit inside some 5×5
square. That is 25 ant cells × 4 headings × 2^25 colourings, i.e. 3,355,443,200 starting
configurations up to translation.

* `langton_5x5`: it eventually builds the standard highway.
* `langton_5x5_bound`: it is on the highway after 351,374 moves.
* `langton_5x5_sharp`: one of them is on no highway of any period after 351,373 moves.

Only the 5 × 2^25 = 167,772,160 first exits are computed (`Ant/Escape.lean`), with the fast checker
(`Ant/FastDef.lean`, proved sound in `Ant/Fast.lean`), in 40 parts (`Sweep5/`). All of them except one
are on the highway at most 340,080 moves after the exit, and the exit comes after at most 85 moves.
The exception, `slowest`, needs 351,373 moves after the exit. Two moves before that exit the ant was
outside the square, so no start in the square takes more than one move to get there.
-/

open Std

namespace Ant

/-- The colouring left out in each column (`2 ^ 25` means none). -/
def leftOut (c : Nat) : Nat := if c = 0 then 6863823 else 2 ^ 25

theorem exits5_all (c p : Nat) (hc : c < 5) (hp : p < 8) :
    Fast.checkExits 5 c (leftOut c) (p * 2 ^ 22) (2 ^ 22) = true := by
  match c, p, hc, hp with
  | 0, 0, _, _ => exact exits5_0_0
  | 0, 1, _, _ => exact exits5_0_1
  | 0, 2, _, _ => exact exits5_0_2
  | 0, 3, _, _ => exact exits5_0_3
  | 0, 4, _, _ => exact exits5_0_4
  | 0, 5, _, _ => exact exits5_0_5
  | 0, 6, _, _ => exact exits5_0_6
  | 0, 7, _, _ => exact exits5_0_7
  | 1, 0, _, _ => exact exits5_1_0
  | 1, 1, _, _ => exact exits5_1_1
  | 1, 2, _, _ => exact exits5_1_2
  | 1, 3, _, _ => exact exits5_1_3
  | 1, 4, _, _ => exact exits5_1_4
  | 1, 5, _, _ => exact exits5_1_5
  | 1, 6, _, _ => exact exits5_1_6
  | 1, 7, _, _ => exact exits5_1_7
  | 2, 0, _, _ => exact exits5_2_0
  | 2, 1, _, _ => exact exits5_2_1
  | 2, 2, _, _ => exact exits5_2_2
  | 2, 3, _, _ => exact exits5_2_3
  | 2, 4, _, _ => exact exits5_2_4
  | 2, 5, _, _ => exact exits5_2_5
  | 2, 6, _, _ => exact exits5_2_6
  | 2, 7, _, _ => exact exits5_2_7
  | 3, 0, _, _ => exact exits5_3_0
  | 3, 1, _, _ => exact exits5_3_1
  | 3, 2, _, _ => exact exits5_3_2
  | 3, 3, _, _ => exact exits5_3_3
  | 3, 4, _, _ => exact exits5_3_4
  | 3, 5, _, _ => exact exits5_3_5
  | 3, 6, _, _ => exact exits5_3_6
  | 3, 7, _, _ => exact exits5_3_7
  | 4, 0, _, _ => exact exits5_4_0
  | 4, 1, _, _ => exact exits5_4_1
  | 4, 2, _, _ => exact exits5_4_2
  | 4, 3, _, _ => exact exits5_4_3
  | 4, 4, _, _ => exact exits5_4_4
  | 4, 5, _, _ => exact exits5_4_5
  | 4, 6, _, _ => exact exits5_4_6
  | 4, 7, _, _ => exact exits5_4_7
  | c + 5, _, h, _ => exact absurd h (by omega)
  | _, p + 8, _, h => exact absurd h (by omega)

/-- The slowest exit state: ant above column 0. -/
def slowest : IState := Fast.slowState 5 0 6863823

theorem slowest_check : checkBy 351373 3400 slowest = true := by native_decide

theorem box5 (s : State) (x0 y0 : Int) (hant : InBox 5 x0 y0 s.pos)
    (hblack : ∀ q, s.board q = true → InBox 5 x0 y0 q) : HighwayBy 351374 s := by
  refine highwayBy_of_exits 5 351374 (fun s n hin he => ?_) s x0 y0 hant hblack
  have cover : ∀ c, c < 5 → ∀ k, k < 2 ^ (5 * 5) →
      ∃ m n, m ≤ k ∧ k < m + n ∧ Fast.checkExits 5 c (leftOut c) m n = true := by
    intro c hc k hk
    have hk' : k < 2 ^ 25 := hk
    exact ⟨k / 2 ^ 22 * 2 ^ 22, 2 ^ 22, by omega, by omega, exits5_all c _ hc (by omega)⟩
  rcases Fast.exits_of_checkExits 5 (by decide) leftOut cover _ he with h | h
  · -- every other exit state: at most 85 moves inside, then at most `LIMIT`
    have hn : n ≤ 85 := by
      by_cases h0 : n = 0
      · omega
      · obtain ⟨k, hk, hout⟩ := exit_within s (hin 0 (by omega))
        have : n ≤ k := Nat.le_of_not_lt fun hlt => hout (hin k hlt)
        omega
    refine h.of_run.mono ?_
    have : Fast.LIMIT = 340080 := rfl
    omega
  · obtain ⟨c, hc, hx, hcoded⟩ := h
    have hc0 : c = 0 := by
      apply Classical.byContradiction
      intro h0
      simp only [leftOut, ite_eq_right h0] at hx
      exact absurd hx (by decide)
    subst hc0
    have hby : HighwayBy 351373 (run s n) := by
      rw [← hcoded.toState]; exact checkBy_sound _ _ _ slowest_check
    refine hby.of_run.mono ?_
    -- two moves before this exit the ant was outside
    have hn : n < 2 := by
      apply Nat.lt_of_not_le
      intro h2
      have hrun : run (run s (n - 2)) 2 = run s n := by rw [← run_add]; congr 1; omega
      have hb := two_back _ hrun
      have hpos : (run s n).pos = (0, 5) := Prod.ext hcoded.column hcoded.exit.above
      have hcell : (run s n).board (0, 4) = false := by
        have := hcoded.cells 20 (by decide)
        exact this.trans (by decide)
      have e1 : sub ((0, 5) : Point) Dir.N.delta = (0, 4) := by decide
      simp only [hpos, hcoded.exit.dir, e1, hcell] at hb
      have hbox := hin (n - 2) (by omega)
      rw [hb] at hbox
      exact absurd hbox (by simp only [InBox]; decide)
    omega

/-- **The 5×5 theorem.** If the ant and every black cell lie in one 5×5 square, then from some
time `T` on the ant runs the standard period-104 highway, moving by `v = (±2, ±2)` each period. -/
theorem langton_5x5 (s : State) (x0 y0 : Int) (hant : InBox 5 x0 y0 s.pos)
    (hblack : ∀ q, s.board q = true → InBox 5 x0 y0 q) :
    ∃ T v, Diagonal v ∧ StandardHighwayFrom s T v :=
  (box5 s x0 y0 hant hblack).builds

/-- **Uniform bound.** Every such configuration is on the highway after at most 351,374 moves. -/
theorem langton_5x5_bound (s : State) (x0 y0 : Int) (hant : InBox 5 x0 y0 s.pos)
    (hblack : ∀ q, s.board q = true → InBox 5 x0 y0 q) :
    ∃ v, Diagonal v ∧ HighwayFrom s 351374 104 v :=
  (box5 s x0 y0 hant hblack).bound

/-! ## The bound is sharp

The slowest start, with the ant on the black cell `A`, facing north (y up):
```
. # . # .
. . # # #
# . # # #
# . # # #
A # . . #
```
-/

def worst5Cells : List Point :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 4), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3), (3, 4),
   (4, 0), (4, 1), (4, 2), (4, 3)]

def worst5 : State := { board := fun q => decide (q ∈ worst5Cells), pos := (0, 0), dir := .N }

def worst5I : IState := { black := HashSet.ofList worst5Cells, pos := (0, 0), dir := .N }

theorem worst5I_toState : worst5I.toState = worst5 := by
  apply State.ext'
  · funext q
    simp only [IState.toState, worst5I, worst5, HashSet.contains_ofList, List.contains_eq_mem]
  · rfl
  · rfl

theorem worst5I_dirs : (irun (351373 + 104) worst5I).dir ≠ (irun 351373 worst5I).dir := by
  native_decide

theorem dirs_toState {c : IState} {m n : Nat} (h : (irun m c).dir ≠ (irun n c).dir) :
    (run c.toState m).dir ≠ (run c.toState n).dir := by
  rw [← irun_toState, ← irun_toState]; exact h

theorem worst5_fits : InBox 5 0 0 worst5.pos ∧ ∀ q, worst5.board q = true → InBox 5 0 0 q := by
  refine ⟨by simp only [InBox, worst5]; decide, fun q hq => ?_⟩
  have h : ∀ q, q ∈ worst5Cells → 0 ≤ q.1 ∧ q.1 < 0 + ((5 : Nat) : Int) ∧ 0 ≤ q.2 ∧
      q.2 < 0 + ((5 : Nat) : Int) := by decide
  exact h q (of_decide_eq_true hq)

/-- **The bound 351,374 is sharp.** One configuration that fits in a 5×5 square is not on a periodic
highway of any period after 351,373 moves. -/
theorem langton_5x5_sharp :
    ∃ s : State, (∃ x0 y0, InBox 5 x0 y0 s.pos ∧ ∀ q, s.board q = true → InBox 5 x0 y0 q) ∧
      ∀ P v, 0 < P → ¬ HighwayFrom s 351373 P v := by
  refine ⟨worst5, ⟨0, 0, worst5_fits⟩, fun P v hP => ?_⟩
  obtain ⟨u, -, hb⟩ := langton_5x5_bound worst5 0 0 worst5_fits.1 worst5_fits.2
  refine not_highway_of_dirs hb (by decide) ?_ P v hP
  rw [← worst5I_toState]
  exact dirs_toState worst5I_dirs

end Ant
