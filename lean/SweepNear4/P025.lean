import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 298 to 300: 13,366,499 starts. -/
theorem Ant.near4_025 : Ant.Near.checkTops Ant.near4 3 298 3 = true := by native_decide
