import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 233 to 238: 13,064,133 starts. -/
theorem Ant.near4_009 : Ant.Near.checkTops Ant.near4 3 233 6 = true := by native_decide
