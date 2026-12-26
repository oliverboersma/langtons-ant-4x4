import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 380: 9,145,651 starts. -/
theorem Ant.near4_079 : Ant.Near.checkTops Ant.near4 3 380 1 = true := by native_decide
