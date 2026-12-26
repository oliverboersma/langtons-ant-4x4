import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 375: 8,789,376 starts. -/
theorem Ant.near4_074 : Ant.Near.checkTops Ant.near4 3 375 1 = true := by native_decide
