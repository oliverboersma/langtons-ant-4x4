import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 440: 14,197,701 starts. -/
theorem Ant.near4_139 : Ant.Near.checkTops Ant.near4 3 440 1 = true := by native_decide
