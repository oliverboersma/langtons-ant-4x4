import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 438: 14,004,978 starts. -/
theorem Ant.near4_137 : Ant.Near.checkTops Ant.near4 3 438 1 = true := by native_decide
