import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 408: 11,319,893 starts. -/
theorem Ant.near4_107 : Ant.Near.checkTops Ant.near4 3 408 1 = true := by native_decide
