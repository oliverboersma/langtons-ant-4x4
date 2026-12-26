import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 372: 8,580,119 starts. -/
theorem Ant.near4_071 : Ant.Near.checkTops Ant.near4 3 372 1 = true := by native_decide
