import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 411: 11,571,432 starts. -/
theorem Ant.near4_110 : Ant.Near.checkTops Ant.near4 3 411 1 = true := by native_decide
