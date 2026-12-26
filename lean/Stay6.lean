import Ant.Exact

/-! An ant inside a 6×6 square has left it after at most 164 moves, whatever the board. -/

theorem Ant.stay6_0 : Ant.columnLeaves 6 164 0 = true := by native_decide

theorem Ant.stay6_1 : Ant.columnLeaves 6 164 1 = true := by native_decide

theorem Ant.stay6_2 : Ant.columnLeaves 6 164 2 = true := by native_decide

theorem Ant.stay6_3 : Ant.columnLeaves 6 164 3 = true := by native_decide

theorem Ant.stay6_4 : Ant.columnLeaves 6 164 4 = true := by native_decide

theorem Ant.stay6_5 : Ant.columnLeaves 6 164 5 = true := by native_decide
