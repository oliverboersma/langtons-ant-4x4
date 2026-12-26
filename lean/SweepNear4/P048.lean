import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 347 to 348: 13,988,267 starts. -/
theorem Ant.near4_048 : Ant.Near.checkTops Ant.near4 3 347 2 = true := by native_decide
