import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 383: 9,363,968 starts. -/
theorem Ant.near4_082 : Ant.Near.checkTops Ant.near4 3 383 1 = true := by native_decide
