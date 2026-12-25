import Ant.Fast

/-- 5×5 exit states: column 2, part 3 of 8. -/
theorem Ant.exits5_2_3 : Ant.Fast.checkExits 5 2 (2 ^ 25) (3 * 2 ^ 22) (2 ^ 22) = true := by
  native_decide
