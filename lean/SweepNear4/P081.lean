import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 382: 9,290,814 starts. -/
theorem Ant.near4_081 : Ant.Near.checkTops Ant.near4 3 382 1 = true := by native_decide
