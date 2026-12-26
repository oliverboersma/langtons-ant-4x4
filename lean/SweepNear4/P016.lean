import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 268 to 271: 13,050,811 starts. -/
theorem Ant.near4_016 : Ant.Near.checkTops Ant.near4 3 268 4 = true := by native_decide
