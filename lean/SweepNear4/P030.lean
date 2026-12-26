import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 311 to 312: 10,075,781 starts. -/
theorem Ant.near4_030 : Ant.Near.checkTops Ant.near4 3 311 2 = true := by native_decide
