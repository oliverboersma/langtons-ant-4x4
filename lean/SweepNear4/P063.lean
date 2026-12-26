import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 364: 8,038,395 starts. -/
theorem Ant.near4_063 : Ant.Near.checkTops Ant.near4 3 364 1 = true := by native_decide
