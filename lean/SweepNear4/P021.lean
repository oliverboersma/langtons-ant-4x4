import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 286 to 288: 11,820,959 starts. -/
theorem Ant.near4_021 : Ant.Near.checkTops Ant.near4 3 286 3 = true := by native_decide
