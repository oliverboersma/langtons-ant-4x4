import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 389: 9,810,970 starts. -/
theorem Ant.near4_088 : Ant.Near.checkTops Ant.near4 3 389 1 = true := by native_decide
