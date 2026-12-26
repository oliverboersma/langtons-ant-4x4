import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 304 to 306: 14,187,383 starts. -/
theorem Ant.near4_027 : Ant.Near.checkTops Ant.near4 3 304 3 = true := by native_decide
