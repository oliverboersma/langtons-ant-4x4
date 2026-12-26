import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 428: 13,067,483 starts. -/
theorem Ant.near4_127 : Ant.Near.checkTops Ant.near4 3 428 1 = true := by native_decide
