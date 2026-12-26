import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 429: 13,159,290 starts. -/
theorem Ant.near4_128 : Ant.Near.checkTops Ant.near4 3 429 1 = true := by native_decide
