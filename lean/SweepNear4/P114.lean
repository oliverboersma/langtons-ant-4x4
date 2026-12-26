import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 415: 11,912,576 starts. -/
theorem Ant.near4_114 : Ant.Near.checkTops Ant.near4 3 415 1 = true := by native_decide
