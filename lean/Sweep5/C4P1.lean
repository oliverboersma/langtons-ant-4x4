import Ant.Fast

/-- 5×5 exit states: column 4, part 1 of 8. -/
theorem Ant.exits5_4_1 : Ant.Fast.checkExits 5 4 (2 ^ 25) (1 * 2 ^ 22) (2 ^ 22) = true := by
  native_decide
