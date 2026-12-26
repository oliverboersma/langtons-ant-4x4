import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 406: 11,154,242 starts. -/
theorem Ant.near4_105 : Ant.Near.checkTops Ant.near4 3 406 1 = true := by native_decide
