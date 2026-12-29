import Ant.Near4Def
import SweepNear4.P000
import SweepNear4.P001
import SweepNear4.P002
import SweepNear4.P003
import SweepNear4.P004
import SweepNear4.P005
import SweepNear4.P006
import SweepNear4.P007
import SweepNear4.P008
import SweepNear4.P009
import SweepNear4.P010
import SweepNear4.P011
import SweepNear4.P012
import SweepNear4.P013
import SweepNear4.P014
import SweepNear4.P015
import SweepNear4.P016
import SweepNear4.P017
import SweepNear4.P018
import SweepNear4.P019
import SweepNear4.P020
import SweepNear4.P021
import SweepNear4.P022
import SweepNear4.P023
import SweepNear4.P024
import SweepNear4.P025
import SweepNear4.P026
import SweepNear4.P027
import SweepNear4.P028
import SweepNear4.P029
import SweepNear4.P030
import SweepNear4.P031
import SweepNear4.P032
import SweepNear4.P033
import SweepNear4.P034
import SweepNear4.P035
import SweepNear4.P036
import SweepNear4.P037
import SweepNear4.P038
import SweepNear4.P039
import SweepNear4.P040
import SweepNear4.P041
import SweepNear4.P042
import SweepNear4.P043
import SweepNear4.P044
import SweepNear4.P045
import SweepNear4.P046
import SweepNear4.P047
import SweepNear4.P048
import SweepNear4.P049
import SweepNear4.P050
import SweepNear4.P051
import SweepNear4.P052
import SweepNear4.P053
import SweepNear4.P054
import SweepNear4.P055
import SweepNear4.P056
import SweepNear4.P057
import SweepNear4.P058
import SweepNear4.P059
import SweepNear4.P060
import SweepNear4.P061
import SweepNear4.P062
import SweepNear4.P063
import SweepNear4.P064
import SweepNear4.P065
import SweepNear4.P066
import SweepNear4.P067
import SweepNear4.P068
import SweepNear4.P069
import SweepNear4.P070
import SweepNear4.P071
import SweepNear4.P072
import SweepNear4.P073
import SweepNear4.P074
import SweepNear4.P075
import SweepNear4.P076
import SweepNear4.P077
import SweepNear4.P078
import SweepNear4.P079
import SweepNear4.P080
import SweepNear4.P081
import SweepNear4.P082
import SweepNear4.P083
import SweepNear4.P084
import SweepNear4.P085
import SweepNear4.P086
import SweepNear4.P087
import SweepNear4.P088
import SweepNear4.P089
import SweepNear4.P090
import SweepNear4.P091
import SweepNear4.P092
import SweepNear4.P093
import SweepNear4.P094
import SweepNear4.P095
import SweepNear4.P096
import SweepNear4.P097
import SweepNear4.P098
import SweepNear4.P099
import SweepNear4.P100
import SweepNear4.P101
import SweepNear4.P102
import SweepNear4.P103
import SweepNear4.P104
import SweepNear4.P105
import SweepNear4.P106
import SweepNear4.P107
import SweepNear4.P108
import SweepNear4.P109
import SweepNear4.P110
import SweepNear4.P111
import SweepNear4.P112
import SweepNear4.P113
import SweepNear4.P114
import SweepNear4.P115
import SweepNear4.P116
import SweepNear4.P117
import SweepNear4.P118
import SweepNear4.P119
import SweepNear4.P120
import SweepNear4.P121
import SweepNear4.P122
import SweepNear4.P123
import SweepNear4.P124
import SweepNear4.P125
import SweepNear4.P126
import SweepNear4.P127
import SweepNear4.P128
import SweepNear4.P129
import SweepNear4.P130
import SweepNear4.P131
import SweepNear4.P132
import SweepNear4.P133
import SweepNear4.P134
import SweepNear4.P135
import SweepNear4.P136
import SweepNear4.P137
import SweepNear4.P138
import SweepNear4.P139

/-!
# Up to four black cells near the ant

Take any start with at most four black cells, all within 10 cells of the ant in each direction, with
any position and heading of the ant. With the ant facing north that is 1,568,894,692 starts.

* `near4_highway`: it eventually builds the standard highway.
* `near4_bound`: it is on the highway after 353,829 moves.
* `near4_sharp`: one of them is on no highway of any period after 353,828 moves.

All starts are computed one at a time, in 140 parts (`SweepNear4/`). The checker is
`Ant/Near.lean`, where it is also proved sound.
-/

open Std

namespace Ant

open Near

theorem near4_blank : checkBlank near4 = true := by native_decide

theorem near4_tops (j : Nat) (hj : j < near4.size) :
    ∃ m n, m ≤ j ∧ j < m + n ∧ checkTops near4 3 m n = true := by
  have hj : j < 441 := hj
  rcases Nat.lt_or_ge j 136 with h | h
  · exact ⟨0, 136, by omega, by omega, near4_000⟩
  rcases Nat.lt_or_ge j 161 with h | h
  · exact ⟨136, 25, by omega, by omega, near4_001⟩
  rcases Nat.lt_or_ge j 178 with h | h
  · exact ⟨161, 17, by omega, by omega, near4_002⟩
  rcases Nat.lt_or_ge j 191 with h | h
  · exact ⟨178, 13, by omega, by omega, near4_003⟩
  rcases Nat.lt_or_ge j 202 with h | h
  · exact ⟨191, 11, by omega, by omega, near4_004⟩
  rcases Nat.lt_or_ge j 211 with h | h
  · exact ⟨202, 9, by omega, by omega, near4_005⟩
  rcases Nat.lt_or_ge j 219 with h | h
  · exact ⟨211, 8, by omega, by omega, near4_006⟩
  rcases Nat.lt_or_ge j 226 with h | h
  · exact ⟨219, 7, by omega, by omega, near4_007⟩
  rcases Nat.lt_or_ge j 233 with h | h
  · exact ⟨226, 7, by omega, by omega, near4_008⟩
  rcases Nat.lt_or_ge j 239 with h | h
  · exact ⟨233, 6, by omega, by omega, near4_009⟩
  rcases Nat.lt_or_ge j 245 with h | h
  · exact ⟨239, 6, by omega, by omega, near4_010⟩
  rcases Nat.lt_or_ge j 250 with h | h
  · exact ⟨245, 5, by omega, by omega, near4_011⟩
  rcases Nat.lt_or_ge j 255 with h | h
  · exact ⟨250, 5, by omega, by omega, near4_012⟩
  rcases Nat.lt_or_ge j 260 with h | h
  · exact ⟨255, 5, by omega, by omega, near4_013⟩
  rcases Nat.lt_or_ge j 264 with h | h
  · exact ⟨260, 4, by omega, by omega, near4_014⟩
  rcases Nat.lt_or_ge j 268 with h | h
  · exact ⟨264, 4, by omega, by omega, near4_015⟩
  rcases Nat.lt_or_ge j 272 with h | h
  · exact ⟨268, 4, by omega, by omega, near4_016⟩
  rcases Nat.lt_or_ge j 276 with h | h
  · exact ⟨272, 4, by omega, by omega, near4_017⟩
  rcases Nat.lt_or_ge j 280 with h | h
  · exact ⟨276, 4, by omega, by omega, near4_018⟩
  rcases Nat.lt_or_ge j 283 with h | h
  · exact ⟨280, 3, by omega, by omega, near4_019⟩
  rcases Nat.lt_or_ge j 286 with h | h
  · exact ⟨283, 3, by omega, by omega, near4_020⟩
  rcases Nat.lt_or_ge j 289 with h | h
  · exact ⟨286, 3, by omega, by omega, near4_021⟩
  rcases Nat.lt_or_ge j 292 with h | h
  · exact ⟨289, 3, by omega, by omega, near4_022⟩
  rcases Nat.lt_or_ge j 295 with h | h
  · exact ⟨292, 3, by omega, by omega, near4_023⟩
  rcases Nat.lt_or_ge j 298 with h | h
  · exact ⟨295, 3, by omega, by omega, near4_024⟩
  rcases Nat.lt_or_ge j 301 with h | h
  · exact ⟨298, 3, by omega, by omega, near4_025⟩
  rcases Nat.lt_or_ge j 304 with h | h
  · exact ⟨301, 3, by omega, by omega, near4_026⟩
  rcases Nat.lt_or_ge j 307 with h | h
  · exact ⟨304, 3, by omega, by omega, near4_027⟩
  rcases Nat.lt_or_ge j 309 with h | h
  · exact ⟨307, 2, by omega, by omega, near4_028⟩
  rcases Nat.lt_or_ge j 311 with h | h
  · exact ⟨309, 2, by omega, by omega, near4_029⟩
  rcases Nat.lt_or_ge j 313 with h | h
  · exact ⟨311, 2, by omega, by omega, near4_030⟩
  rcases Nat.lt_or_ge j 315 with h | h
  · exact ⟨313, 2, by omega, by omega, near4_031⟩
  rcases Nat.lt_or_ge j 317 with h | h
  · exact ⟨315, 2, by omega, by omega, near4_032⟩
  rcases Nat.lt_or_ge j 319 with h | h
  · exact ⟨317, 2, by omega, by omega, near4_033⟩
  rcases Nat.lt_or_ge j 321 with h | h
  · exact ⟨319, 2, by omega, by omega, near4_034⟩
  rcases Nat.lt_or_ge j 323 with h | h
  · exact ⟨321, 2, by omega, by omega, near4_035⟩
  rcases Nat.lt_or_ge j 325 with h | h
  · exact ⟨323, 2, by omega, by omega, near4_036⟩
  rcases Nat.lt_or_ge j 327 with h | h
  · exact ⟨325, 2, by omega, by omega, near4_037⟩
  rcases Nat.lt_or_ge j 329 with h | h
  · exact ⟨327, 2, by omega, by omega, near4_038⟩
  rcases Nat.lt_or_ge j 331 with h | h
  · exact ⟨329, 2, by omega, by omega, near4_039⟩
  rcases Nat.lt_or_ge j 333 with h | h
  · exact ⟨331, 2, by omega, by omega, near4_040⟩
  rcases Nat.lt_or_ge j 335 with h | h
  · exact ⟨333, 2, by omega, by omega, near4_041⟩
  rcases Nat.lt_or_ge j 337 with h | h
  · exact ⟨335, 2, by omega, by omega, near4_042⟩
  rcases Nat.lt_or_ge j 339 with h | h
  · exact ⟨337, 2, by omega, by omega, near4_043⟩
  rcases Nat.lt_or_ge j 341 with h | h
  · exact ⟨339, 2, by omega, by omega, near4_044⟩
  rcases Nat.lt_or_ge j 343 with h | h
  · exact ⟨341, 2, by omega, by omega, near4_045⟩
  rcases Nat.lt_or_ge j 345 with h | h
  · exact ⟨343, 2, by omega, by omega, near4_046⟩
  rcases Nat.lt_or_ge j 347 with h | h
  · exact ⟨345, 2, by omega, by omega, near4_047⟩
  rcases Nat.lt_or_ge j 349 with h | h
  · exact ⟨347, 2, by omega, by omega, near4_048⟩
  rcases Nat.lt_or_ge j 351 with h | h
  · exact ⟨349, 2, by omega, by omega, near4_049⟩
  rcases Nat.lt_or_ge j 352 with h | h
  · exact ⟨351, 1, by omega, by omega, near4_050⟩
  rcases Nat.lt_or_ge j 353 with h | h
  · exact ⟨352, 1, by omega, by omega, near4_051⟩
  rcases Nat.lt_or_ge j 354 with h | h
  · exact ⟨353, 1, by omega, by omega, near4_052⟩
  rcases Nat.lt_or_ge j 355 with h | h
  · exact ⟨354, 1, by omega, by omega, near4_053⟩
  rcases Nat.lt_or_ge j 356 with h | h
  · exact ⟨355, 1, by omega, by omega, near4_054⟩
  rcases Nat.lt_or_ge j 357 with h | h
  · exact ⟨356, 1, by omega, by omega, near4_055⟩
  rcases Nat.lt_or_ge j 358 with h | h
  · exact ⟨357, 1, by omega, by omega, near4_056⟩
  rcases Nat.lt_or_ge j 359 with h | h
  · exact ⟨358, 1, by omega, by omega, near4_057⟩
  rcases Nat.lt_or_ge j 360 with h | h
  · exact ⟨359, 1, by omega, by omega, near4_058⟩
  rcases Nat.lt_or_ge j 361 with h | h
  · exact ⟨360, 1, by omega, by omega, near4_059⟩
  rcases Nat.lt_or_ge j 362 with h | h
  · exact ⟨361, 1, by omega, by omega, near4_060⟩
  rcases Nat.lt_or_ge j 363 with h | h
  · exact ⟨362, 1, by omega, by omega, near4_061⟩
  rcases Nat.lt_or_ge j 364 with h | h
  · exact ⟨363, 1, by omega, by omega, near4_062⟩
  rcases Nat.lt_or_ge j 365 with h | h
  · exact ⟨364, 1, by omega, by omega, near4_063⟩
  rcases Nat.lt_or_ge j 366 with h | h
  · exact ⟨365, 1, by omega, by omega, near4_064⟩
  rcases Nat.lt_or_ge j 367 with h | h
  · exact ⟨366, 1, by omega, by omega, near4_065⟩
  rcases Nat.lt_or_ge j 368 with h | h
  · exact ⟨367, 1, by omega, by omega, near4_066⟩
  rcases Nat.lt_or_ge j 369 with h | h
  · exact ⟨368, 1, by omega, by omega, near4_067⟩
  rcases Nat.lt_or_ge j 370 with h | h
  · exact ⟨369, 1, by omega, by omega, near4_068⟩
  rcases Nat.lt_or_ge j 371 with h | h
  · exact ⟨370, 1, by omega, by omega, near4_069⟩
  rcases Nat.lt_or_ge j 372 with h | h
  · exact ⟨371, 1, by omega, by omega, near4_070⟩
  rcases Nat.lt_or_ge j 373 with h | h
  · exact ⟨372, 1, by omega, by omega, near4_071⟩
  rcases Nat.lt_or_ge j 374 with h | h
  · exact ⟨373, 1, by omega, by omega, near4_072⟩
  rcases Nat.lt_or_ge j 375 with h | h
  · exact ⟨374, 1, by omega, by omega, near4_073⟩
  rcases Nat.lt_or_ge j 376 with h | h
  · exact ⟨375, 1, by omega, by omega, near4_074⟩
  rcases Nat.lt_or_ge j 377 with h | h
  · exact ⟨376, 1, by omega, by omega, near4_075⟩
  rcases Nat.lt_or_ge j 378 with h | h
  · exact ⟨377, 1, by omega, by omega, near4_076⟩
  rcases Nat.lt_or_ge j 379 with h | h
  · exact ⟨378, 1, by omega, by omega, near4_077⟩
  rcases Nat.lt_or_ge j 380 with h | h
  · exact ⟨379, 1, by omega, by omega, near4_078⟩
  rcases Nat.lt_or_ge j 381 with h | h
  · exact ⟨380, 1, by omega, by omega, near4_079⟩
  rcases Nat.lt_or_ge j 382 with h | h
  · exact ⟨381, 1, by omega, by omega, near4_080⟩
  rcases Nat.lt_or_ge j 383 with h | h
  · exact ⟨382, 1, by omega, by omega, near4_081⟩
  rcases Nat.lt_or_ge j 384 with h | h
  · exact ⟨383, 1, by omega, by omega, near4_082⟩
  rcases Nat.lt_or_ge j 385 with h | h
  · exact ⟨384, 1, by omega, by omega, near4_083⟩
  rcases Nat.lt_or_ge j 386 with h | h
  · exact ⟨385, 1, by omega, by omega, near4_084⟩
  rcases Nat.lt_or_ge j 387 with h | h
  · exact ⟨386, 1, by omega, by omega, near4_085⟩
  rcases Nat.lt_or_ge j 388 with h | h
  · exact ⟨387, 1, by omega, by omega, near4_086⟩
  rcases Nat.lt_or_ge j 389 with h | h
  · exact ⟨388, 1, by omega, by omega, near4_087⟩
  rcases Nat.lt_or_ge j 390 with h | h
  · exact ⟨389, 1, by omega, by omega, near4_088⟩
  rcases Nat.lt_or_ge j 391 with h | h
  · exact ⟨390, 1, by omega, by omega, near4_089⟩
  rcases Nat.lt_or_ge j 392 with h | h
  · exact ⟨391, 1, by omega, by omega, near4_090⟩
  rcases Nat.lt_or_ge j 393 with h | h
  · exact ⟨392, 1, by omega, by omega, near4_091⟩
  rcases Nat.lt_or_ge j 394 with h | h
  · exact ⟨393, 1, by omega, by omega, near4_092⟩
  rcases Nat.lt_or_ge j 395 with h | h
  · exact ⟨394, 1, by omega, by omega, near4_093⟩
  rcases Nat.lt_or_ge j 396 with h | h
  · exact ⟨395, 1, by omega, by omega, near4_094⟩
  rcases Nat.lt_or_ge j 397 with h | h
  · exact ⟨396, 1, by omega, by omega, near4_095⟩
  rcases Nat.lt_or_ge j 398 with h | h
  · exact ⟨397, 1, by omega, by omega, near4_096⟩
  rcases Nat.lt_or_ge j 399 with h | h
  · exact ⟨398, 1, by omega, by omega, near4_097⟩
  rcases Nat.lt_or_ge j 400 with h | h
  · exact ⟨399, 1, by omega, by omega, near4_098⟩
  rcases Nat.lt_or_ge j 401 with h | h
  · exact ⟨400, 1, by omega, by omega, near4_099⟩
  rcases Nat.lt_or_ge j 402 with h | h
  · exact ⟨401, 1, by omega, by omega, near4_100⟩
  rcases Nat.lt_or_ge j 403 with h | h
  · exact ⟨402, 1, by omega, by omega, near4_101⟩
  rcases Nat.lt_or_ge j 404 with h | h
  · exact ⟨403, 1, by omega, by omega, near4_102⟩
  rcases Nat.lt_or_ge j 405 with h | h
  · exact ⟨404, 1, by omega, by omega, near4_103⟩
  rcases Nat.lt_or_ge j 406 with h | h
  · exact ⟨405, 1, by omega, by omega, near4_104⟩
  rcases Nat.lt_or_ge j 407 with h | h
  · exact ⟨406, 1, by omega, by omega, near4_105⟩
  rcases Nat.lt_or_ge j 408 with h | h
  · exact ⟨407, 1, by omega, by omega, near4_106⟩
  rcases Nat.lt_or_ge j 409 with h | h
  · exact ⟨408, 1, by omega, by omega, near4_107⟩
  rcases Nat.lt_or_ge j 410 with h | h
  · exact ⟨409, 1, by omega, by omega, near4_108⟩
  rcases Nat.lt_or_ge j 411 with h | h
  · exact ⟨410, 1, by omega, by omega, near4_109⟩
  rcases Nat.lt_or_ge j 412 with h | h
  · exact ⟨411, 1, by omega, by omega, near4_110⟩
  rcases Nat.lt_or_ge j 413 with h | h
  · exact ⟨412, 1, by omega, by omega, near4_111⟩
  rcases Nat.lt_or_ge j 414 with h | h
  · exact ⟨413, 1, by omega, by omega, near4_112⟩
  rcases Nat.lt_or_ge j 415 with h | h
  · exact ⟨414, 1, by omega, by omega, near4_113⟩
  rcases Nat.lt_or_ge j 416 with h | h
  · exact ⟨415, 1, by omega, by omega, near4_114⟩
  rcases Nat.lt_or_ge j 417 with h | h
  · exact ⟨416, 1, by omega, by omega, near4_115⟩
  rcases Nat.lt_or_ge j 418 with h | h
  · exact ⟨417, 1, by omega, by omega, near4_116⟩
  rcases Nat.lt_or_ge j 419 with h | h
  · exact ⟨418, 1, by omega, by omega, near4_117⟩
  rcases Nat.lt_or_ge j 420 with h | h
  · exact ⟨419, 1, by omega, by omega, near4_118⟩
  rcases Nat.lt_or_ge j 421 with h | h
  · exact ⟨420, 1, by omega, by omega, near4_119⟩
  rcases Nat.lt_or_ge j 422 with h | h
  · exact ⟨421, 1, by omega, by omega, near4_120⟩
  rcases Nat.lt_or_ge j 423 with h | h
  · exact ⟨422, 1, by omega, by omega, near4_121⟩
  rcases Nat.lt_or_ge j 424 with h | h
  · exact ⟨423, 1, by omega, by omega, near4_122⟩
  rcases Nat.lt_or_ge j 425 with h | h
  · exact ⟨424, 1, by omega, by omega, near4_123⟩
  rcases Nat.lt_or_ge j 426 with h | h
  · exact ⟨425, 1, by omega, by omega, near4_124⟩
  rcases Nat.lt_or_ge j 427 with h | h
  · exact ⟨426, 1, by omega, by omega, near4_125⟩
  rcases Nat.lt_or_ge j 428 with h | h
  · exact ⟨427, 1, by omega, by omega, near4_126⟩
  rcases Nat.lt_or_ge j 429 with h | h
  · exact ⟨428, 1, by omega, by omega, near4_127⟩
  rcases Nat.lt_or_ge j 430 with h | h
  · exact ⟨429, 1, by omega, by omega, near4_128⟩
  rcases Nat.lt_or_ge j 431 with h | h
  · exact ⟨430, 1, by omega, by omega, near4_129⟩
  rcases Nat.lt_or_ge j 432 with h | h
  · exact ⟨431, 1, by omega, by omega, near4_130⟩
  rcases Nat.lt_or_ge j 433 with h | h
  · exact ⟨432, 1, by omega, by omega, near4_131⟩
  rcases Nat.lt_or_ge j 434 with h | h
  · exact ⟨433, 1, by omega, by omega, near4_132⟩
  rcases Nat.lt_or_ge j 435 with h | h
  · exact ⟨434, 1, by omega, by omega, near4_133⟩
  rcases Nat.lt_or_ge j 436 with h | h
  · exact ⟨435, 1, by omega, by omega, near4_134⟩
  rcases Nat.lt_or_ge j 437 with h | h
  · exact ⟨436, 1, by omega, by omega, near4_135⟩
  rcases Nat.lt_or_ge j 438 with h | h
  · exact ⟨437, 1, by omega, by omega, near4_136⟩
  rcases Nat.lt_or_ge j 439 with h | h
  · exact ⟨438, 1, by omega, by omega, near4_137⟩
  rcases Nat.lt_or_ge j 440 with h | h
  · exact ⟨439, 1, by omega, by omega, near4_138⟩
  rcases Nat.lt_or_ge j 441 with h | h
  · exact ⟨440, 1, by omega, by omega, near4_139⟩
  omega

theorem near4_all (s : State) (S : List Point) (hS : S.length ≤ 4)
    (hblack : ∀ q, s.board q = true → q ∈ S ∧ Within 10 s.pos q) : HighwayBy 353829 s :=
  near_sound (c := near4) near4_blank near4_tops s S hS hblack

/-- **Four black cells near the ant.** If all black cells are among at most four cells, each within
10 cells of the ant in each direction, the ant eventually builds the standard highway. -/
theorem near4_highway (s : State) (S : List Point) (hS : S.length ≤ 4)
    (hblack : ∀ q, s.board q = true → q ∈ S ∧ Within 10 s.pos q) :
    ∃ T v, Diagonal v ∧ StandardHighwayFrom s T v :=
  (near4_all s S hS hblack).builds

/-- **Uniform bound.** Every such start is on the highway after at most 353,829 moves. -/
theorem near4_bound (s : State) (S : List Point) (hS : S.length ≤ 4)
    (hblack : ∀ q, s.board q = true → q ∈ S ∧ Within 10 s.pos q) :
    ∃ v, Diagonal v ∧ HighwayFrom s 353829 104 v :=
  (near4_all s S hS hblack).bound

/-! ## The bound is sharp -/

/-- The black cells of the slowest start, relative to the ant. -/
def slowest4 : List Point := [(-7, 7), (8, -3), (9, -10), (-10, -10)]

def worst4 : State := { board := fun q => decide (q ∈ slowest4), pos := (0, 0), dir := .N }

def worst4I : IState := { black := HashSet.ofList slowest4, pos := (0, 0), dir := .N }

theorem worst4I_toState : worst4I.toState = worst4 := by
  apply State.ext'
  · funext q
    simp only [IState.toState, worst4I, worst4, HashSet.contains_ofList, List.contains_eq_mem]
  · rfl
  · rfl

theorem worst4I_dirs : (irun (353828 + 104) worst4I).dir ≠ (irun 353828 worst4I).dir := by
  native_decide

theorem worst4_near : ∀ q, worst4.board q = true → q ∈ slowest4 ∧ Within 10 worst4.pos q := by
  intro q hq
  have h : q ∈ slowest4 := of_decide_eq_true hq
  have hall : ∀ q, q ∈ slowest4 → (0 : Int) - ((10 : Nat) : Int) ≤ q.1 ∧
      q.1 ≤ 0 + ((10 : Nat) : Int) ∧ (0 : Int) - ((10 : Nat) : Int) ≤ q.2 ∧
      q.2 ≤ 0 + ((10 : Nat) : Int) := by decide
  exact ⟨h, hall q h⟩

/-- **The bound 353,829 is sharp.** One such start is not on a periodic highway of any period after
353,828 moves. -/
theorem near4_sharp :
    ∃ (s : State) (S : List Point), S.length ≤ 4 ∧
      (∀ q, s.board q = true → q ∈ S ∧ Within 10 s.pos q) ∧
      ∀ P v, 0 < P → ¬ HighwayFrom s 353828 P v := by
  refine ⟨worst4, slowest4, by decide, worst4_near, fun P v hP => ?_⟩
  obtain ⟨u, -, hb⟩ := near4_bound worst4 slowest4 (by decide) worst4_near
  refine not_highway_of_dirs hb (by decide) ?_ P v hP
  rw [← worst4I_toState]
  exact dirs_toState worst4I_dirs

end Ant
#print axioms Ant.near4_highway
#print axioms Ant.near4_bound
#print axioms Ant.near4_sharp
