import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 435: 13,719,176 starts. -/
theorem Ant.near4_134 : Ant.Near.checkTops Ant.near4 3 435 1 = true := by native_decide
