import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 260 to 263: 11,922,835 starts. -/
theorem Ant.near4_014 : Ant.Near.checkTops Ant.near4 3 260 4 = true := by native_decide
