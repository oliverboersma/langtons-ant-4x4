import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 374: 8,719,250 starts. -/
theorem Ant.near4_073 : Ant.Near.checkTops Ant.near4 3 374 1 = true := by native_decide
