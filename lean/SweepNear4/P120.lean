import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 421: 12,436,762 starts. -/
theorem Ant.near4_120 : Ant.Near.checkTops Ant.near4 3 421 1 = true := by native_decide
