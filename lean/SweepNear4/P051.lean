import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 352: 7,269,329 starts. -/
theorem Ant.near4_051 : Ant.Near.checkTops Ant.near4 3 352 1 = true := by native_decide
