import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 420: 12,348,351 starts. -/
theorem Ant.near4_119 : Ant.Near.checkTops Ant.near4 3 420 1 = true := by native_decide
