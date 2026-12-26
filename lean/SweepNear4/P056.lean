import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 357: 7,583,514 starts. -/
theorem Ant.near4_056 : Ant.Near.checkTops Ant.near4 3 357 1 = true := by native_decide
