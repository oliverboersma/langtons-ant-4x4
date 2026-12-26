import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 333 to 334: 12,364,848 starts. -/
theorem Ant.near4_041 : Ant.Near.checkTops Ant.near4 3 333 2 = true := by native_decide
