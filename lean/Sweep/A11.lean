import Ant.Checker

/-! Every colouring of the 4×4 square, ant on cell 11 facing north.
Trust: `native_decide` (the Lean compiler and runtime run the checker). -/

namespace Ant
theorem checkAnt_11 : checkAnt 11 = true := by native_decide
end Ant
