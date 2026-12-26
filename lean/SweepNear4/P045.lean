import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 341 to 342: 13,276,156 starts. -/
theorem Ant.near4_045 : Ant.Near.checkTops Ant.near4 3 341 2 = true := by native_decide
