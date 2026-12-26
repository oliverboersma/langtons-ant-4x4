import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 376: 8,859,877 starts. -/
theorem Ant.near4_075 : Ant.Near.checkTops Ant.near4 3 376 1 = true := by native_decide
