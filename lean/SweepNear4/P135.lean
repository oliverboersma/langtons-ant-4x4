import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 436: 13,814,007 starts. -/
theorem Ant.near4_135 : Ant.Near.checkTops Ant.near4 3 436 1 = true := by native_decide
