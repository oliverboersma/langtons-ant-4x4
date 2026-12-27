import Of6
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
* `langton_6x6_sharp` (in `Of6.lean`): one of them is on no highway of any period after 500,147 moves.

The argument is in `Of6.lean`. This file adds the 1,536 computed parts.

Kenichi Osaki found this result, with the slowest start, by a GPU search
(https://github.com/To-marigi/langtons-ant-highway, `box6_all`). This is a proof of it.
-/

namespace Ant

theorem parts6 : AllParts6 := by
  intro c p hc hp
  match c, hc with
  | 0, _ => exact column6_0 p hp
  | 1, _ => exact column6_1 p hp
  | 2, _ => exact column6_2 p hp
  | 3, _ => exact column6_3 p hp
  | 4, _ => exact column6_4 p hp
  | 5, _ => exact column6_5 p hp
  | c + 6, h => exact absurd h (by omega)

/-- **The 6×6 theorem.** If the ant and every black cell lie in one 6×6 square, then from some
time `T` on the ant runs the standard period-104 highway, moving by `v = (±2, ±2)` each period. -/
theorem langton_6x6 (s : State) (x0 y0 : Int) (hant : InBox 6 x0 y0 s.pos)
    (hblack : ∀ q, s.board q = true → InBox 6 x0 y0 q) :
    ∃ T v, Diagonal v ∧ StandardHighwayFrom s T v :=
  (box6_of_parts parts6 s x0 y0 hant hblack).builds

/-- **Uniform bound.** Every such configuration is on the highway after at most 500,148 moves. -/
theorem langton_6x6_bound (s : State) (x0 y0 : Int) (hant : InBox 6 x0 y0 s.pos)
    (hblack : ∀ q, s.board q = true → InBox 6 x0 y0 q) :
    ∃ v, Diagonal v ∧ HighwayFrom s 500148 104 v :=
  langton_6x6_of_parts parts6 s x0 y0 hant hblack

end Ant
