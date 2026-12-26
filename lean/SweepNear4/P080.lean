import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 381: 9,218,042 starts. -/
theorem Ant.near4_080 : Ant.Near.checkTops Ant.near4 3 381 1 = true := by native_decide
