import Ant.Fast

/-- 5×5 exit states: column 0, part 5 of 8. -/
theorem Ant.exits5_0_5 : Ant.Fast.checkExits 5 0 6863823 (5 * 2 ^ 22) (2 ^ 22) = true := by
  native_decide
