import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 211 to 218: 13,164,874 starts. -/
theorem Ant.near4_006 : Ant.Near.checkTops Ant.near4 3 211 8 = true := by native_decide
