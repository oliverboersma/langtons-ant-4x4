import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 412: 11,656,099 starts. -/
theorem Ant.near4_111 : Ant.Near.checkTops Ant.near4 3 412 1 = true := by native_decide
