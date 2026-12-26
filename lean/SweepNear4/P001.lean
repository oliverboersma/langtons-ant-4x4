import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 136 to 160: 13,606,775 starts. -/
theorem Ant.near4_001 : Ant.Near.checkTops Ant.near4 3 136 25 = true := by native_decide
