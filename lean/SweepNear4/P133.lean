import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 434: 13,624,780 starts. -/
theorem Ant.near4_133 : Ant.Near.checkTops Ant.near4 3 434 1 = true := by native_decide
