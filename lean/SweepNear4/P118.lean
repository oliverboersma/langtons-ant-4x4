import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 419: 12,260,360 starts. -/
theorem Ant.near4_118 : Ant.Near.checkTops Ant.near4 3 419 1 = true := by native_decide
