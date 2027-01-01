/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.WeightedObstruction

/-!
# Weights for 20-vertex cores

Each list assigns weights in the order of the independent six-sets returned by `indeps`.
The four row sizes are checked separately. The local recursion and heartbeat allowances
cover the enumeration of the independent sets and the arithmetic on the weight blocks.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine

/-- Adjacency masks of representative 10 in the 20-vertex catalogue (numbered from zero). -/
def core20_10 : Array ℕ :=
  #[8326, 655369, 786449, 262674, 132108, 135744, 265248, 49409, 598144, 41000, 82000, 45120,
    84000, 133889, 791680, 199296, 300288, 303154, 213068, 16646]

private def weights20_10 : List ℕ :=
  [2694, 44, 1627, 0, 36, 27, 3, 1311, 8, 1311, 0, 22, 1, 6, 4459, 3343, 9161, 188, 4, 1057,
    17, 2694, 4, 1311, 8525, 1, 8, 6, 188, 233, 4, 55, 74, 1, 638, 4459, 113, 44, 3, 2,
    311, 31, 1057, 311, 11370, 7382, 11370, 36, 250, 7382, 3343, 13131, 74, 1409, 386,
    2171, 2171, 2, 23359, 311, 6869, 11370, 6869, 7382, 2171, 9161, 91, 311, 638, 3, 8,
    113, 122, 3343, 479, 22, 6869, 479, 386, 188, 638, 11370, 14111, 5534, 22, 14111,
    5534, 233, 91, 5534, 4149, 6869, 6869, 6869, 6869, 11370, 6869, 915, 4459, 6869, 1514,
    2694, 792, 983, 1627, 11370, 1879, 5534, 9161, 1879, 18821, 1311, 737, 5534, 1311,
    2694, 6392, 11370, 359, 9161, 26977, 11370, 479, 792, 983, 4149, 9845, 6869, 11370,
    1627, 1627, 3343, 1627, 4149, 311, 44, 386, 9161, 1879, 6869, 11370, 6869, 14111,
    3343, 1514, 1627, 2171, 39, 6869, 188, 445, 4149, 4459, 9161, 9161, 11370, 334, 386,
    4149, 74, 479, 2694, 20226, 5534, 6869, 638, 11370, 11370, 22, 0, 64, 0, 1, 9, 1, 1,
    792, 792, 9161, 85, 792, 14111, 5534, 85, 2171, 2, 11370, 2694, 3, 27, 122, 74, 23359,
    2694, 4149, 18821, 13131, 445, 41, 217, 6869, 269, 13131, 10580, 5150, 5150, 141,
    1514, 5948, 983, 1311, 15165, 6869, 479, 2694, 23359, 11370, 113, 5150, 3111, 11370,
    2171, 41, 106, 13131, 141, 141, 1514, 2694, 4459, 1220, 26977, 9845, 792, 9161, 2507,
    7933, 11370, 5534, 3111]

set_option maxHeartbeats 8000000 in
-- Enumerate the independent sets and combine the blocks for each possible row.
set_option maxRecDepth 10000 in
/-- Representative 10 on 20 vertices admits a weight list and two coefficients witnessing
`Blocked` for 6 independent rows of sizes three through six totaling at most 30. They rule out
such rows if each independent six-set is missed by at most one row. -/
theorem blocked20_10 : Blocked core20_10 6 30 := by
  apply of_audits core20_10 6 30 weights20_10 368581 40383 <;> decide +kernel

/-- Adjacency masks of representative 11 in the 20-vertex catalogue (numbered from zero). -/
def core20_11 : Array ℕ :=
  #[524802, 43009, 610304, 2400, 4320, 139288, 278552, 67856, 37000, 87041, 567808, 132234,
    262932, 279586, 139844, 197890, 295556, 313376, 208960, 1029]

private def weights20_11 : List ℕ :=
  [101, 5, 8473, 23, 14025, 180, 7605, 8783, 10901, 7336, 84, 1257, 2677, 1677, 332, 6128,
    258, 612, 11, 1401, 298, 3571, 1089, 2583, 5306, 68, 81, 846, 2983, 977, 10901, 4594,
    9, 3702, 13529, 1936, 15624, 5911, 459, 6585, 530, 383, 2583, 1936, 1936, 2775, 14539,
    1257, 9439, 2318, 1452, 3571, 3838, 2583, 1802, 6128, 6128, 17406, 174, 943, 3978,
    4594, 31, 2983, 2583, 267, 1257, 18044, 51, 4594, 3838, 4594, 287, 5911, 113, 6585,
    1452, 2677, 13529, 6128, 4937, 459, 23, 19, 17, 25, 9785, 5306, 12144, 7884, 5306,
    117, 530, 1401, 2236, 2081, 17406, 511, 6827, 1213, 38, 6585, 4124, 3205, 267, 84,
    2775, 7605, 57, 15, 1050, 2318, 53, 7077, 11, 4275, 20, 8473, 2157, 7605, 3323, 1505,
    2983, 8, 208, 12589, 3323, 12589, 2775, 53, 9785, 707, 9785, 26, 2318, 530, 7605, 6,
    658, 13, 68, 11, 1089, 22395, 5306, 49, 2583, 4, 5306, 2491, 81, 162, 20102, 18706,
    15624, 6585, 20102, 4275, 258, 4124, 180, 1351, 511, 3571, 2877, 4594, 2007, 1401,
    476, 20102, 2583, 2877, 6827, 6585, 14539, 2491, 14025, 14, 1617, 787, 5500, 4275,
    2081, 18044, 6128, 25, 223, 14539, 2983, 7884, 12589, 12589, 10143, 5118, 2318, 2007,
    12144, 2, 383, 14025, 25, 357, 46, 658, 2, 2007, 22, 9, 53, 61, 2983, 5911, 26, 332,
    10515, 12144, 20102, 2236, 12144, 4275, 4594, 1505, 7605, 249, 46, 33, 26, 32, 309,
    977, 2081, 846, 397, 3978, 9439, 3702, 320, 61, 7077, 6128]

set_option maxHeartbeats 8000000 in
-- Enumerate the independent sets and combine the blocks for each possible row.
set_option maxRecDepth 10000 in
/-- Representative 11 on 20 vertices admits a weight list and two coefficients witnessing
`Blocked` for 6 independent rows of sizes three through six totaling at most 30. They rule out
such rows if each independent six-set is missed by at most one row. -/
theorem blocked20_11 : Blocked core20_11 6 30 := by
  apply of_audits core20_11 6 30 weights20_11 344287 35524 <;> decide +kernel

/-- Adjacency masks of representative 12 in the 20-vertex catalogue (numbered from zero). -/
def core20_12 : Array ℕ :=
  #[526338, 139297, 802880, 131728, 263432, 36994, 67844, 81960, 41040, 41992, 82448, 282689,
    665632, 267010, 134276, 394016, 394432, 118794, 108564, 4101]

private def weights20_12 : List ℕ :=
  [0, 0, 0, 2, 54, 0, 8234, 2, 30, 27, 6, 0, 519, 0, 1, 0, 21, 1, 6, 8, 2678, 7, 242, 1213,
    320, 2, 2335, 10593, 702, 27, 15075, 24420, 59, 31, 277, 10593, 5501, 15, 10073, 5, 4,
    2816, 1815, 7, 13, 334, 10219, 53, 6, 0, 2678, 5345, 1222, 10903, 0, 0, 0, 3323,
    13147, 35, 48, 5156, 5955, 15293, 787, 10670, 1, 3623, 916, 433, 0, 3137, 0, 14, 430,
    4, 43, 590, 16915, 10593, 4, 5, 18844, 11801, 22, 180, 2352, 66, 7181, 34, 219, 9,
    7391, 18844, 86, 18709, 251, 8234, 1951, 534, 738, 117, 10593, 427, 24, 4, 2, 0, 799,
    15293, 8597, 5581, 1276, 8234, 9173, 6586, 3597, 6129, 13147, 5501, 3348, 267, 37,
    1882, 32, 18844, 1, 32, 549, 225, 446, 6399, 1028, 1516, 430, 6828, 17037, 11384, 42,
    8234, 4008, 2096, 85, 131, 13728, 36, 5194, 2404, 14027, 37, 793, 24245, 7078, 7885,
    18844, 3115, 10145, 10517, 11801, 446, 0, 2796, 1, 10145, 27, 1, 0, 1020, 12, 2, 616,
    181, 0, 0, 0, 13053, 13053, 4938, 20, 545, 14, 43, 23053, 13, 0, 18, 18709, 16915,
    8722, 18, 23388, 85, 9173, 110, 2697, 18, 17, 7, 2697, 1505, 4, 79, 18844, 1361,
    11221, 6129, 456, 300, 12, 79, 590, 1178, 10, 35, 538, 16435, 418, 11, 1020, 526,
    5744, 2878, 8, 179, 10293, 5345, 11801, 810, 0, 1, 347, 35, 5, 11801, 188, 1, 6173,
    2602, 3838, 6354, 8293, 2602, 4465, 427, 8848, 11801, 14647, 793, 1313, 26816, 7129,
    4276]

set_option maxHeartbeats 8000000 in
-- Enumerate the independent sets and combine the blocks for each possible row.
set_option maxRecDepth 10000 in
/-- Representative 12 on 20 vertices admits a weight list and two coefficients witnessing
`Blocked` for 6 independent rows of sizes three through six totaling at most 30. They rule out
such rows if each independent six-set is missed by at most one row. -/
theorem blocked20_12 : Blocked core20_12 6 30 := by
  apply of_audits core20_12 6 30 weights20_12 377640 42195 <;> decide +kernel

/-- Adjacency masks of representative 13 in the 20-vertex catalogue (numbered from zero). -/
def core20_13 : Array ℕ :=
  #[526338, 139393, 803072, 262320, 131400, 132616, 263696, 36874, 67604, 41056, 82016,
    282881, 665728, 86530, 44036, 213632, 304384, 299058, 198732, 4101]

private def weights20_13 : List ℕ :=
  [0, 0, 13, 1, 11611, 4, 4720, 0, 29, 3, 5, 2, 1, 0, 1968, 0, 0, 0, 1151, 3803, 91, 0, 7, 1,
    56, 1615, 58, 76, 214, 104, 2, 7538, 1292, 27448, 41, 1075, 14051, 29, 0, 10126, 8705,
    611, 3, 2, 195, 1, 32, 5672, 33, 78, 8, 0, 1, 11527, 821, 7297, 4755, 15938, 8, 0, 0,
    1015, 13, 15, 19781, 0, 3, 9389, 50, 5091, 494, 583, 78, 7870, 16, 455, 1439, 6008,
    609, 14, 25, 0, 59, 613, 20, 4929, 17314, 7619, 13, 14410, 693, 3402, 5651, 1439,
    5036, 19, 8488, 2356, 3317, 10921, 3439, 5316, 4237, 11200, 6503, 305, 3317, 82, 6766,
    1990, 16522, 9089, 2460, 705, 965, 120, 221, 470, 29604, 7, 4377, 11000, 468, 9321,
    1524, 22037, 440, 7, 19924, 13801, 10384, 1668, 13506, 3414, 13361, 111, 2092, 64,
    525, 1004, 3211, 6889, 11281, 1, 4537, 7511, 11200, 1552, 2154, 24638, 3501, 0, 882,
    5259, 1926, 6790, 1403, 9628, 755, 14884, 0, 5146, 17756, 19, 0, 1091, 59, 32, 6, 5,
    0, 0, 10, 0, 0, 1067, 8218, 6598, 6864, 869, 11, 27, 0, 82, 112, 13554, 116, 12, 8992,
    102, 21488, 1118, 47, 1947, 8071, 6, 4, 2, 6790, 6, 206, 0, 2, 1, 225, 15, 17314,
    8307, 1615, 145, 1259, 654, 3669, 17314, 6503, 9389, 21334, 4237, 13409, 172, 3695,
    1990, 2077, 4073, 609, 8705, 173, 17190, 8643, 2532, 794, 41, 9457, 5091, 4253, 257,
    2862, 4755, 12167, 4268, 2741, 8643, 7870, 229, 1067, 47, 423, 554, 708, 11652, 755,
    23259]

set_option maxHeartbeats 8000000 in
-- Enumerate the independent sets and combine the blocks for each possible row.
set_option maxRecDepth 10000 in
/-- Representative 13 on 20 vertices admits a weight list and two coefficients witnessing
`Blocked` for 6 independent rows of sizes three through six totaling at most 30. They rule out
such rows if each independent six-set is missed by at most one row. -/
theorem blocked20_13 : Blocked core20_13 6 30 := by
  apply of_audits core20_13 6 30 weights20_13 328921 32451 <;> decide +kernel

/-- Adjacency masks of representative 14 in the 20-vertex catalogue (numbered from zero). -/
def core20_14 : Array ℕ :=
  #[589830, 36897, 34881, 573568, 565504, 67650, 139300, 69896, 147600, 87040, 141824, 263204,
    262786, 263248, 262920, 196638, 295585, 820544, 227328, 131097]

private def weights20_14 : List ℕ :=
  [3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968,
    3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968,
    3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968,
    3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968,
    3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968,
    3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968,
    3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968,
    3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968,
    3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968,
    3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968,
    3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968,
    3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968,
    3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968,
    3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968,
    3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968,
    3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968,
    3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968,
    3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968, 3968]

set_option maxHeartbeats 8000000 in
-- Enumerate the independent sets and combine the blocks for each possible row.
set_option maxRecDepth 10000 in
/-- Representative 14 on 20 vertices admits a weight list and two coefficients witnessing
`Blocked` for 6 independent rows of sizes three through six totaling at most 30. They rule out
such rows if each independent six-set is missed by at most one row. -/
theorem blocked20_14 : Blocked core20_14 6 30 := by
  apply of_audits core20_14 6 30 weights20_14 345222 35713 <;> decide +kernel

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
