import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 321 to 322: 11,077,606 starts. -/
theorem Ant.near4_035 : Ant.Near.checkTops Ant.near4 3 321 2 = true := by native_decide
