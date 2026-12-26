import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 430: 13,251,526 starts. -/
theorem Ant.near4_129 : Ant.Near.checkTops Ant.near4 3 430 1 = true := by native_decide
