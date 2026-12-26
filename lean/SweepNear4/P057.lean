import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 358: 7,647,418 starts. -/
theorem Ant.near4_057 : Ant.Near.checkTops Ant.near4 3 358 1 = true := by native_decide
