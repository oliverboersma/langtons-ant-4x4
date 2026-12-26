import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 360: 7,776,301 starts. -/
theorem Ant.near4_059 : Ant.Near.checkTops Ant.near4 3 360 1 = true := by native_decide
