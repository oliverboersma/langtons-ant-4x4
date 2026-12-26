import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 362: 7,906,624 starts. -/
theorem Ant.near4_061 : Ant.Near.checkTops Ant.near4 3 362 1 = true := by native_decide
