import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 289 to 291: 12,195,518 starts. -/
theorem Ant.near4_022 : Ant.Near.checkTops Ant.near4 3 289 3 = true := by native_decide
