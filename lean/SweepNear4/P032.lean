import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 315 to 316: 10,468,923 starts. -/
theorem Ant.near4_032 : Ant.Near.checkTops Ant.near4 3 315 2 = true := by native_decide
