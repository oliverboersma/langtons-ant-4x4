import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 388: 9,735,503 starts. -/
theorem Ant.near4_087 : Ant.Near.checkTops Ant.near4 3 388 1 = true := by native_decide
