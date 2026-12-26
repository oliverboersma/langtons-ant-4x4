import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 403: 10,908,808 starts. -/
theorem Ant.near4_102 : Ant.Near.checkTops Ant.near4 3 403 1 = true := by native_decide
