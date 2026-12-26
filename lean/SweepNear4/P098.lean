import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 399: 10,587,200 starts. -/
theorem Ant.near4_098 : Ant.Near.checkTops Ant.near4 3 399 1 = true := by native_decide
