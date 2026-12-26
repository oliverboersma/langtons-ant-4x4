import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 426: 12,885,152 starts. -/
theorem Ant.near4_125 : Ant.Near.checkTops Ant.near4 3 426 1 = true := by native_decide
