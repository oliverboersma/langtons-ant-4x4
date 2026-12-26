import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 361: 7,841,282 starts. -/
theorem Ant.near4_060 : Ant.Near.checkTops Ant.near4 3 361 1 = true := by native_decide
