import Ant.Fast

/-- 5×5 exit states: column 3, part 1 of 8. -/
theorem Ant.exits5_3_1 : Ant.Fast.checkExits 5 3 (2 ^ 25) (1 * 2 ^ 22) (2 ^ 22) = true := by
  native_decide
