import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 407: 11,236,864 starts. -/
theorem Ant.near4_106 : Ant.Near.checkTops Ant.near4 3 407 1 = true := by native_decide
