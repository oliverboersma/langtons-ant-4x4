import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 309 to 310: 9,882,956 starts. -/
theorem Ant.near4_029 : Ant.Near.checkTops Ant.near4 3 309 2 = true := by native_decide
