import Ant.Near4Def

/-- Up to four black cells within 10 of the ant, largest cell number 401: 10,747,202 starts. -/
theorem Ant.near4_100 : Ant.Near.checkTops Ant.near4 3 401 1 = true := by native_decide
