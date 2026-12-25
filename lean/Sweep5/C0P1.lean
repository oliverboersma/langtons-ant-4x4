import Ant.Fast

/-- 5×5 exit states: column 0, part 1 of 8, except the slowest one (`Box5.lean`). -/
theorem Ant.exits5_0_1 : Ant.Fast.checkExits 5 0 6863823 (1 * 2 ^ 22) (2 ^ 22) = true := by
  native_decide
