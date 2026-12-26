import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 337 to 338: 12,815,102 starts. -/
theorem Ant.near4_043 : Ant.Near.checkTops Ant.near4 3 337 2 = true := by native_decide
