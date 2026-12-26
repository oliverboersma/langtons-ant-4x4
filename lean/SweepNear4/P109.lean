import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 410: 11,487,176 starts. -/
theorem Ant.near4_109 : Ant.Near.checkTops Ant.near4 3 410 1 = true := by native_decide
