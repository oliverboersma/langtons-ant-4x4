import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 327 to 328: 11,709,437 starts. -/
theorem Ant.near4_038 : Ant.Near.checkTops Ant.near4 3 327 2 = true := by native_decide
