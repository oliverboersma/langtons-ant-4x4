import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 219 to 225: 12,768,966 starts. -/
theorem Ant.near4_007 : Ant.Near.checkTops Ant.near4 3 219 7 = true := by native_decide
