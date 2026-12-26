import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 295 to 297: 12,968,207 starts. -/
theorem Ant.near4_024 : Ant.Near.checkTops Ant.near4 3 295 3 = true := by native_decide
