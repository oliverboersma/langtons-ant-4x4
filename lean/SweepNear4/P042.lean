import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 335 to 336: 12,588,633 starts. -/
theorem Ant.near4_042 : Ant.Near.checkTops Ant.near4 3 335 2 = true := by native_decide
