import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 359: 7,711,680 starts. -/
theorem Ant.near4_058 : Ant.Near.checkTops Ant.near4 3 359 1 = true := by native_decide
