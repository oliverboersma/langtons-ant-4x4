import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 413: 11,741,178 starts. -/
theorem Ant.near4_112 : Ant.Near.checkTops Ant.near4 3 413 1 = true := by native_decide
