import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 264 to 267: 12,478,327 starts. -/
theorem Ant.near4_015 : Ant.Near.checkTops Ant.near4 3 264 4 = true := by native_decide
