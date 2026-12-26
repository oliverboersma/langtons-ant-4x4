import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 384: 9,437,505 starts. -/
theorem Ant.near4_083 : Ant.Near.checkTops Ant.near4 3 384 1 = true := by native_decide
