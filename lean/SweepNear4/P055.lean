import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 356: 7,519,967 starts. -/
theorem Ant.near4_055 : Ant.Near.checkTops Ant.near4 3 356 1 = true := by native_decide
