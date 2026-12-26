import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 365: 8,104,826 starts. -/
theorem Ant.near4_064 : Ant.Near.checkTops Ant.near4 3 365 1 = true := by native_decide
