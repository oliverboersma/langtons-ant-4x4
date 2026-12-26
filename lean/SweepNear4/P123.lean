import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 424: 12,704,525 starts. -/
theorem Ant.near4_123 : Ant.Near.checkTops Ant.near4 3 424 1 = true := by native_decide
