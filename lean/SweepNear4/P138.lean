import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 439: 14,101,120 starts. -/
theorem Ant.near4_138 : Ant.Near.checkTops Ant.near4 3 439 1 = true := by native_decide
