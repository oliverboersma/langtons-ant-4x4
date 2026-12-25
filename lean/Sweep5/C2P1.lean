import Ant.Fast

/-- 5×5 exit states: column 2, part 1 of 8. -/
theorem Ant.exits5_2_1 : Ant.Fast.checkExits 5 2 (2 ^ 25) (1 * 2 ^ 22) (2 ^ 22) = true := by
  native_decide
