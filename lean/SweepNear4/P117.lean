import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 418: 12,172,788 starts. -/
theorem Ant.near4_117 : Ant.Near.checkTops Ant.near4 3 418 1 = true := by native_decide
