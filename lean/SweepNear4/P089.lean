import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 390: 9,886,826 starts. -/
theorem Ant.near4_089 : Ant.Near.checkTops Ant.near4 3 390 1 = true := by native_decide
