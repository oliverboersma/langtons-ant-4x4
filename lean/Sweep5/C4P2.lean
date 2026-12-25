import Ant.Fast

/-- 5×5 exit states: column 4, part 2 of 8. -/
theorem Ant.exits5_4_2 : Ant.Fast.checkExits 5 4 (2 ^ 25) (2 * 2 ^ 22) (2 ^ 22) = true := by
  native_decide
