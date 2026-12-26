import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 339 to 340: 13,044,271 starts. -/
theorem Ant.near4_044 : Ant.Near.checkTops Ant.near4 3 339 2 = true := by native_decide
