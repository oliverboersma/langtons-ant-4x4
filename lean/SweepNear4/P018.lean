import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 276 to 279: 14,247,779 starts. -/
theorem Ant.near4_018 : Ant.Near.checkTops Ant.near4 3 276 4 = true := by native_decide
