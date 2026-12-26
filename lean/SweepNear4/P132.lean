import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 433: 13,530,818 starts. -/
theorem Ant.near4_132 : Ant.Near.checkTops Ant.near4 3 433 1 = true := by native_decide
