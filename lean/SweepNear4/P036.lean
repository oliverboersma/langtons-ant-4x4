import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 323 to 324: 11,285,623 starts. -/
theorem Ant.near4_036 : Ant.Near.checkTops Ant.near4 3 323 2 = true := by native_decide
