import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 319 to 320: 10,872,161 starts. -/
theorem Ant.near4_034 : Ant.Near.checkTops Ant.near4 3 319 2 = true := by native_decide
