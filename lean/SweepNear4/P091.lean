import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 392: 10,039,709 starts. -/
theorem Ant.near4_091 : Ant.Near.checkTops Ant.near4 3 392 1 = true := by native_decide
