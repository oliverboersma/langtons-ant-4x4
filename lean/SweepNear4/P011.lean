import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 245 to 249: 12,559,955 starts. -/
theorem Ant.near4_011 : Ant.Near.checkTops Ant.near4 3 245 5 = true := by native_decide
