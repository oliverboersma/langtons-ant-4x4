import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 405: 11,072,026 starts. -/
theorem Ant.near4_104 : Ant.Near.checkTops Ant.near4 3 405 1 = true := by native_decide
