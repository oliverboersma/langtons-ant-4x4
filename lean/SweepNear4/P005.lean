import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 202 to 210: 13,120,458 starts. -/
theorem Ant.near4_005 : Ant.Near.checkTops Ant.near4 3 202 9 = true := by native_decide
