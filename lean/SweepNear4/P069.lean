import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 370: 8,442,476 starts. -/
theorem Ant.near4_069 : Ant.Near.checkTops Ant.near4 3 370 1 = true := by native_decide
