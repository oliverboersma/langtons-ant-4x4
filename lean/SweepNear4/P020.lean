import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 283 to 285: 11,454,149 starts. -/
theorem Ant.near4_020 : Ant.Near.checkTops Ant.near4 3 283 3 = true := by native_decide
