import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 343 to 344: 13,510,773 starts. -/
theorem Ant.near4_046 : Ant.Near.checkTops Ant.near4 3 343 2 = true := by native_decide
