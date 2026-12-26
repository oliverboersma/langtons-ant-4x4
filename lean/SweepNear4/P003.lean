import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 178 to 190: 13,516,009 starts. -/
theorem Ant.near4_003 : Ant.Near.checkTops Ant.near4 3 178 13 = true := by native_decide
