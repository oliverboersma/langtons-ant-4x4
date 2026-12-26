import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 385: 9,511,426 starts. -/
theorem Ant.near4_084 : Ant.Near.checkTops Ant.near4 3 385 1 = true := by native_decide
