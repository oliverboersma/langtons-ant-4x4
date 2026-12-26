import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 191 to 201: 13,816,737 starts. -/
theorem Ant.near4_004 : Ant.Near.checkTops Ant.near4 3 191 11 = true := by native_decide
