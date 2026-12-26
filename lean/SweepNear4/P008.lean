import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 226 to 232: 14,015,036 starts. -/
theorem Ant.near4_008 : Ant.Near.checkTops Ant.near4 3 226 7 = true := by native_decide
