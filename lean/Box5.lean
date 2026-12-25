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
# The 5×5 theorem

Every configuration of Langton's ant in which the ant and all black cells fit inside some 5×5
square eventually builds the standard highway. That covers 25 ant cells × 4 headings × 2^25
colourings, i.e. 3,355,443,200 starting configurations up to translation.

Only the 5 × 2^25 = 167,772,160 first exits are computed (`Ant/Escape.lean`), with the fast checker
(`Ant/FastDef.lean`, proved sound in `Ant/Fast.lean`), in 40 parts (`Sweep5/`).
-/

namespace Ant

theorem exits5_all (c p : Nat) (hc : c < 5) (hp : p < 8) :
    Fast.checkExits 5 c (p * 2 ^ 22) (2 ^ 22) = true := by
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

/-- **The 5×5 theorem.** If the ant and every black cell lie in one 5×5 square, then from some
time `T` on the ant runs the standard period-104 highway, moving by `v = (±2, ±2)` each period. -/
theorem langton_5x5 (s : State) (x0 y0 : Int) (hant : InBox 5 x0 y0 s.pos)
    (hblack : ∀ q, s.board q = true → InBox 5 x0 y0 q) :
    ∃ T v, Diagonal v ∧ StandardHighwayFrom s T v := by
  refine highway_of_exits 5 (Fast.exits_of_checkExits 5 (by decide) fun c hc k hk => ?_)
    s x0 y0 hant hblack
  have hk' : k < 2 ^ 25 := hk
  exact ⟨k / 2 ^ 22 * 2 ^ 22, 2 ^ 22, by omega, by omega, exits5_all c _ hc (by omega)⟩

end Ant
