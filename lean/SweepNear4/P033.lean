import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 317 to 318: 10,669,272 starts. -/
theorem Ant.near4_033 : Ant.Near.checkTops Ant.near4 3 317 2 = true := by native_decide
