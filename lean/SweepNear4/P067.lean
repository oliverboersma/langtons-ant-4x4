import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 368: 8,306,313 starts. -/
theorem Ant.near4_067 : Ant.Near.checkTops Ant.near4 3 368 1 = true := by native_decide
