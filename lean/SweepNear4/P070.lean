import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 371: 8,511,112 starts. -/
theorem Ant.near4_070 : Ant.Near.checkTops Ant.near4 3 371 1 = true := by native_decide
