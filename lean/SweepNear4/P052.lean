import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 353: 7,331,458 starts. -/
theorem Ant.near4_052 : Ant.Near.checkTops Ant.near4 3 353 1 = true := by native_decide
