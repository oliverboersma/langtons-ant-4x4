import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 329 to 330: 11,925,266 starts. -/
theorem Ant.near4_039 : Ant.Near.checkTops Ant.near4 3 329 2 = true := by native_decide
