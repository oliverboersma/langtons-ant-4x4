import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 369: 8,374,210 starts. -/
theorem Ant.near4_068 : Ant.Near.checkTops Ant.near4 3 369 1 = true := by native_decide
