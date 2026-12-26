import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 325 to 326: 11,496,228 starts. -/
theorem Ant.near4_037 : Ant.Near.checkTops Ant.near4 3 325 2 = true := by native_decide
