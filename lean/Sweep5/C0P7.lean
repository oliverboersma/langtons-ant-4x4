import Ant.Fast

/-- 5×5 exit states: column 0, part 7 of 8. -/
theorem Ant.exits5_0_7 : Ant.Fast.checkExits 5 0 6863823 (7 * 2 ^ 22) (2 ^ 22) = true := by
  native_decide
