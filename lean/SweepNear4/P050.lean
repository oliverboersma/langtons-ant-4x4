import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 351: 7,207,552 starts. -/
theorem Ant.near4_050 : Ant.Near.checkTops Ant.near4 3 351 1 = true := by native_decide
