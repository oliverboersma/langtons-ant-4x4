import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 393: 10,116,738 starts. -/
theorem Ant.near4_092 : Ant.Near.checkTops Ant.near4 3 393 1 = true := by native_decide
