import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 391: 9,963,072 starts. -/
theorem Ant.near4_090 : Ant.Near.checkTops Ant.near4 3 391 1 = true := by native_decide
