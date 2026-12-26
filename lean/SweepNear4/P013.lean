import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 255 to 259: 14,147,855 starts. -/
theorem Ant.near4_013 : Ant.Near.checkTops Ant.near4 3 255 5 = true := by native_decide
