import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 161 to 177: 13,712,846 starts. -/
theorem Ant.near4_002 : Ant.Near.checkTops Ant.near4 3 161 17 = true := by native_decide
