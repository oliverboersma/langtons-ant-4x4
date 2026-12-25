import Ant.Fast

/-- 5×5 exit states: column 1, part 6 of 8. -/
theorem Ant.exits5_1_6 : Ant.Fast.checkExits 5 1 (2 ^ 25) (6 * 2 ^ 22) (2 ^ 22) = true := by
  native_decide
