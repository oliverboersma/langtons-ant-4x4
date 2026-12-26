import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 355: 7,456,776 starts. -/
theorem Ant.near4_054 : Ant.Near.checkTops Ant.near4 3 355 1 = true := by native_decide
