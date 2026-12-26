import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 239 to 244: 14,088,150 starts. -/
theorem Ant.near4_010 : Ant.Near.checkTops Ant.near4 3 239 6 = true := by native_decide
