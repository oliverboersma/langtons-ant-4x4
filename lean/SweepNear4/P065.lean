import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 366: 8,171,622 starts. -/
theorem Ant.near4_065 : Ant.Near.checkTops Ant.near4 3 366 1 = true := by native_decide
