import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 272 to 275: 13,640,543 starts. -/
theorem Ant.near4_017 : Ant.Near.checkTops Ant.near4 3 272 4 = true := by native_decide
