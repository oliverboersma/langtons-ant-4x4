import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 345 to 346: 13,748,138 starts. -/
theorem Ant.near4_047 : Ant.Near.checkTops Ant.near4 3 345 2 = true := by native_decide
