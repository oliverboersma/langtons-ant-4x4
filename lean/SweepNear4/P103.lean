import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 404: 10,990,215 starts. -/
theorem Ant.near4_103 : Ant.Near.checkTops Ant.near4 3 404 1 = true := by native_decide
