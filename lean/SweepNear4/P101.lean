import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 402: 10,827,804 starts. -/
theorem Ant.near4_101 : Ant.Near.checkTops Ant.near4 3 402 1 = true := by native_decide
