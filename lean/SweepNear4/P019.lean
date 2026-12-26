import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 280 to 282: 11,095,007 starts. -/
theorem Ant.near4_019 : Ant.Near.checkTops Ant.near4 3 280 3 = true := by native_decide
