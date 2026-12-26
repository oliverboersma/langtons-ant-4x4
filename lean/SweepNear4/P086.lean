import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 387: 9,660,424 starts. -/
theorem Ant.near4_086 : Ant.Near.checkTops Ant.near4 3 387 1 = true := by native_decide
