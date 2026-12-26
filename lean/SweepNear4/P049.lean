import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 349 to 350: 14,231,176 starts. -/
theorem Ant.near4_049 : Ant.Near.checkTops Ant.near4 3 349 2 = true := by native_decide
