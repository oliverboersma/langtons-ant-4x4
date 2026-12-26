import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 416: 11,998,897 starts. -/
theorem Ant.near4_115 : Ant.Near.checkTops Ant.near4 3 416 1 = true := by native_decide
