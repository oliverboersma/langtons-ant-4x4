import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 427: 12,976,104 starts. -/
theorem Ant.near4_126 : Ant.Near.checkTops Ant.near4 3 427 1 = true := by native_decide
