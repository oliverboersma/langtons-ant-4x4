import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 396: 10,350,187 starts. -/
theorem Ant.near4_095 : Ant.Near.checkTops Ant.near4 3 396 1 = true := by native_decide
