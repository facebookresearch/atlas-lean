/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.WeightedObstruction

/-!
# Weights for a 21-vertex core

Each list assigns weights in the order of the independent six-sets returned by `indeps`.
The four row sizes are checked separately. The local recursion and heartbeat allowances
cover the enumeration of the independent sets and the arithmetic on the weight blocks.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine

/-- Adjacency masks of representative 3 in the 21-vertex catalogue (numbered from zero). -/
def core21_3 : Array ℕ :=
  #[1048714, 524549, 263186, 262689, 18500, 12360, 1605680, 460801, 364546, 1247240, 626692,
    533136, 1180960, 1099808, 729104, 140608, 18304, 53888, 1573260, 281666, 275009]

private def weights21_3 : List ℕ :=
  [154, 216, 1065, 192, 32, 14, 6, 244, 1, 8194, 408, 18, 142, 636, 1895, 11745, 3, 20644,
    2621, 4, 10, 73, 55, 147, 12, 268, 2, 8393, 19, 9, 71, 52, 203, 229, 7444, 10670, 14,
    25621, 433, 2, 4, 362, 72, 2528, 3137, 5, 299, 8393, 206, 235, 6446, 80, 32, 203, 0,
    101, 7, 0, 1387, 13, 0, 13242, 1387, 24, 80, 126, 717, 380, 14231, 0, 80, 500, 4037,
    0, 0, 578, 185, 345, 25, 6, 10048, 174, 1, 285, 531, 358, 349, 366, 0, 1, 164, 7,
    4891, 17662, 1, 2439, 32, 2621, 0, 17, 72, 109, 5515, 5449, 7625, 11745, 5649, 292,
    578, 341, 25315, 134, 4085, 3175, 2297, 3372, 180, 2215, 292, 18091, 2850, 483, 1438,
    4185, 1602, 5786, 42, 3623, 15111, 2816, 2990, 2816, 2189, 8194, 3412, 2589, 564,
    1421, 1028, 4235, 5998, 5320, 180, 578, 3802, 288, 59, 9463, 10292, 13893, 1473, 901,
    8194, 325, 259, 7095, 1807, 15293, 2112, 3292, 1091, 26, 12030, 40, 22453, 2013, 5010,
    4891, 3372, 4950, 14931, 4891, 51, 945, 636, 23, 5856, 1564, 238, 10170, 1622, 5717,
    838, 500, 466, 17037, 1701, 692, 96, 3412, 341, 408, 4185, 41, 15854, 10799, 5194,
    2215, 1873, 5998, 16, 61, 17662, 5010, 121, 613, 252, 275, 19442, 1078, 1421, 438,
    192, 371, 2749, 53, 9129, 3711, 9129, 5010, 61, 2242, 1661, 16, 7625, 8597, 2242,
    12322, 3847, 2816, 1078, 848, 7011, 13402, 828, 692, 17243, 675, 5649, 172, 934, 1989,
    5786, 9577, 19, 121, 5010, 901, 592, 1404, 337, 494, 158, 3941, 140, 77, 683, 124,
    6523, 15111, 34, 4, 16435, 2955, 57, 449, 18309, 329, 149, 1091, 4775, 4497, 780,
    16239, 3100, 3100, 3711, 19442, 9350, 1371, 3372, 7181, 5581, 16633, 4551, 6763]

set_option maxHeartbeats 8000000 in
-- Enumerate the independent sets and combine the blocks for each possible row.
set_option maxRecDepth 10000 in
/-- Representative 3 on 21 vertices admits a weight list and two coefficients witnessing
`Blocked` for 5 independent rows of sizes three through six totaling at most 24. They rule out
such rows if each independent six-set is missed by at most one row. -/
theorem blocked21_3 : Blocked core21_3 5 24 := by
  apply of_audits core21_3 5 24 weights21_3 377658 37012 <;> decide +kernel

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
