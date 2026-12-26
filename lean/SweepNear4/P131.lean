import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 432: 13,437,289 starts. -/
theorem Ant.near4_131 : Ant.Near.checkTops Ant.near4 3 432 1 = true := by native_decide
