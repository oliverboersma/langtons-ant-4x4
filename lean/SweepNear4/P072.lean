import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 373: 8,649,498 starts. -/
theorem Ant.near4_072 : Ant.Near.checkTops Ant.near4 3 373 1 = true := by native_decide
