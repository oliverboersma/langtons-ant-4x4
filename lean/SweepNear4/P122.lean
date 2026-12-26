import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 423: 12,614,848 starts. -/
theorem Ant.near4_122 : Ant.Near.checkTops Ant.near4 3 423 1 = true := by native_decide
