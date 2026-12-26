import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 363: 7,972,328 starts. -/
theorem Ant.near4_062 : Ant.Near.checkTops Ant.near4 3 363 1 = true := by native_decide
