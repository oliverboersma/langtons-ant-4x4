import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 301 to 303: 13,772,864 starts. -/
theorem Ant.near4_026 : Ant.Near.checkTops Ant.near4 3 301 3 = true := by native_decide
