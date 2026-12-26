import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 386: 9,585,732 starts. -/
theorem Ant.near4_085 : Ant.Near.checkTops Ant.near4 3 386 1 = true := by native_decide
