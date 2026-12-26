import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 307 to 308: 9,692,607 starts. -/
theorem Ant.near4_028 : Ant.Near.checkTops Ant.near4 3 307 2 = true := by native_decide
