import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 250 to 254: 13,338,155 starts. -/
theorem Ant.near4_012 : Ant.Near.checkTops Ant.near4 3 250 5 = true := by native_decide
