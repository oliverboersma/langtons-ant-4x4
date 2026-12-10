import Ant.Checker

/-! Every colouring of the 4×4 square, ant on cell 1 facing north.
Trust: `native_decide` (the Lean compiler and runtime run the checker). -/

namespace Ant
theorem checkAnt_1 : checkAnt 1 = true := by native_decide
end Ant
