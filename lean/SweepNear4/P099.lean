import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 400: 10,667,001 starts. -/
theorem Ant.near4_099 : Ant.Near.checkTops Ant.near4 3 400 1 = true := by native_decide
