import Ant.Fast

/-- 5×5 exit states: column 3, part 3 of 8. -/
theorem Ant.exits5_3_3 : Ant.Fast.checkExits 5 3 (2 ^ 25) (3 * 2 ^ 22) (2 ^ 22) = true := by
  native_decide
