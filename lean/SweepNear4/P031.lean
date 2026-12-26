import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 313 to 314: 10,271,098 starts. -/
theorem Ant.near4_031 : Ant.Near.checkTops Ant.near4 3 313 2 = true := by native_decide
