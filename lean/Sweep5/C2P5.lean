import Ant.Fast

/-- 5×5 exit states: column 2, part 5 of 8. -/
theorem Ant.exits5_2_5 : Ant.Fast.checkExits 5 2 (2 ^ 25) (5 * 2 ^ 22) (2 ^ 22) = true := by
  native_decide
