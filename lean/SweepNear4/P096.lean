import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 397: 10,428,794 starts. -/
theorem Ant.near4_096 : Ant.Near.checkTops Ant.near4 3 397 1 = true := by native_decide
