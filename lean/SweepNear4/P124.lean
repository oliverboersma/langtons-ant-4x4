import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 425: 12,794,626 starts. -/
theorem Ant.near4_124 : Ant.Near.checkTops Ant.near4 3 425 1 = true := by native_decide
