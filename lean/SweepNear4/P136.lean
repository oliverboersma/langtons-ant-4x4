import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 437: 13,909,274 starts. -/
theorem Ant.near4_136 : Ant.Near.checkTops Ant.near4 3 437 1 = true := by native_decide
