import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 398: 10,507,798 starts. -/
theorem Ant.near4_097 : Ant.Near.checkTops Ant.near4 3 398 1 = true := by native_decide
