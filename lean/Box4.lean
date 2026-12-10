import Ant.Square
import Sweep.A00
import Sweep.A01
import Sweep.A02
import Sweep.A03
import Sweep.A04
import Sweep.A05
import Sweep.A06
import Sweep.A07
import Sweep.A08
import Sweep.A09
import Sweep.A10
import Sweep.A11
import Sweep.A12
import Sweep.A13
import Sweep.A14
import Sweep.A15

/-!
# Main theorem

Every configuration of Langton's ant in which the ant and all black cells fit
inside some 4×4 square eventually builds the standard highway. That covers 16 ant
cells × 4 headings × 2^16 colourings, i.e. 4,194,304 starting configurations (up
to translation). The statement's definitions are in `Ant/Spec.lean`.
-/

namespace Ant

theorem checkAnt_all (a : Nat) (ha : a < 16) : checkAnt a = true := by
  match a, ha with
  | 0, _ => exact checkAnt_0
  | 1, _ => exact checkAnt_1
  | 2, _ => exact checkAnt_2
  | 3, _ => exact checkAnt_3
  | 4, _ => exact checkAnt_4
  | 5, _ => exact checkAnt_5
  | 6, _ => exact checkAnt_6
  | 7, _ => exact checkAnt_7
  | 8, _ => exact checkAnt_8
  | 9, _ => exact checkAnt_9
  | 10, _ => exact checkAnt_10
  | 11, _ => exact checkAnt_11
  | 12, _ => exact checkAnt_12
  | 13, _ => exact checkAnt_13
  | 14, _ => exact checkAnt_14
  | 15, _ => exact checkAnt_15
  | n + 16, h => exact absurd h (by omega)

/-- **The 4×4 theorem.** If the ant and every black cell lie in one 4×4 square, then from some
time `T` on the ant runs the standard period-104 highway, moving by `v = (±2, ±2)` each period. -/
theorem langton_4x4 (s : State) (x0 y0 : Int) (hant : InSquare x0 y0 s.pos)
    (hblack : ∀ q, s.board q = true → InSquare x0 y0 q) :
    ∃ T v, Diagonal v ∧ StandardHighwayFrom s T v :=
  fits4_all checkAnt_all s x0 y0 hant hblack

/-- The all-white grid, as a special case. -/
def blank : State := { board := fun _ => false, pos := (0, 0), dir := .N }

theorem blank_builds_highway : ∃ T v, Diagonal v ∧ StandardHighwayFrom blank T v :=
  langton_4x4 blank 0 0 (by simp [InSquare, blank]) (by simp [blank])

end Ant
