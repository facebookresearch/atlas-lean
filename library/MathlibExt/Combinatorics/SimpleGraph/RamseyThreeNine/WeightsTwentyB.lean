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

/-- Adjacency masks of representative 5 in the 20-vertex catalogue (numbered from zero). -/
def core20_5 : Array ℕ :=
  #[140, 112, 278785, 541185, 267266, 559106, 77826, 172033, 525828, 264456, 74000, 135712,
    559184, 279744, 172044, 86176, 427072, 608384, 598548, 397608]

private def weights20_5 : List ℕ :=
  [42323, 26, 1, 2, 0, 73, 142, 49, 1, 16012, 3, 836, 23, 17774, 137, 6058, 11, 0, 0, 0, 0,
    1080, 6, 80, 0, 44, 0, 482, 2, 0, 90, 27, 406, 19, 0, 561, 939, 20, 21, 1531, 1, 16,
    1144, 12995, 8138, 2, 14, 20, 283, 1860, 3180, 7226, 4, 213, 18, 9, 44, 1435, 1,
    17269, 10815, 625, 5042, 9001, 842, 1116, 1921, 1928, 26, 65, 3135, 8651, 69, 143, 41,
    3, 1, 65, 2308, 139, 17, 2544, 5865, 4509, 37, 22059, 7491, 180, 93, 11962, 3794, 0,
    0, 1108, 27, 0, 156, 959, 6, 13666, 2970, 935, 896, 520, 425, 10815, 3646, 4062, 111,
    632, 584, 4092, 470, 14270, 10699, 7794, 1, 0, 229, 33, 34, 72, 121, 57, 7, 1531,
    4365, 11171, 406, 34, 12048, 5189, 586, 13, 2824, 1, 732, 4196, 2499, 4493, 167, 4691,
    704, 9920, 7794, 34, 10737, 52, 1887, 14739, 2970, 4334, 4413, 1762, 200, 1, 4675,
    5536, 18492, 10433, 1658, 2734, 12995, 3633, 13765, 8840, 3646, 10470, 5781, 14739,
    1152, 4226, 2, 892, 180, 2618, 63, 50, 1977, 229, 7305, 20601, 4092, 2647, 379, 0,
    1775, 2359, 5865, 164, 10815, 13765, 22950, 19730, 403, 3794, 7491, 1152, 1860, 206,
    16012, 263, 5865, 4048, 467, 6212, 9569, 11876, 200, 2, 4675, 2095, 778, 2628, 2472,
    8936, 197, 14373, 9197, 14270, 751, 5208, 2, 316, 11962, 3405, 9604, 264, 23792,
    17710, 6996, 4509, 65, 2508, 8316, 2, 3947, 4381, 404, 22786, 547, 641, 2744, 44,
    12048, 11091, 9, 252, 2685, 1195, 8620, 21901]

set_option maxHeartbeats 8000000 in
-- Enumerate the independent sets and combine the blocks for each possible row.
set_option maxRecDepth 10000 in
/-- Representative 5 on 20 vertices admits a weight list and two coefficients witnessing
`Blocked` for 6 independent rows of sizes three through six totaling at most 30. They rule out
such rows if each independent six-set is missed by at most one row. -/
theorem blocked20_5 : Blocked core20_5 6 30 := by
  apply of_audits core20_5 6 30 weights20_5 336098 33886 <;> decide +kernel

/-- Adjacency masks of representative 6 in the 20-vertex catalogue (numbered from zero). -/
def core20_6 : Array ℕ :=
  #[266, 145, 524832, 83969, 45058, 137220, 811008, 84226, 45185, 287748, 662016, 33960,
    263472, 66384, 131784, 395536, 401544, 115744, 102976, 1092]

private def weights20_6 : List ℕ :=
  [3, 2480, 6, 905, 32064, 23, 1, 1498, 33480, 1, 6, 547, 2020, 2990, 0, 2, 6099, 126, 0,
    2599, 3078, 2, 8135, 48, 57, 71, 11660, 9395, 4120, 708, 10354, 6121, 84, 4914, 7791,
    1455, 12575, 1604, 1265, 4134, 2516, 1049, 529, 8494, 0, 0, 4411, 161, 0, 3974, 10466,
    2, 5883, 1, 267, 5, 12174, 2969, 14010, 334, 851, 152, 1681, 845, 12530, 8463, 818,
    7847, 4758, 383, 3541, 192, 20967, 6578, 1, 0, 1627, 3725, 0, 2, 22, 414, 10542,
    20741, 948, 17, 13661, 11744, 2580, 277, 652, 0, 101, 0, 8135, 8403, 5926, 4758, 52,
    2147, 8342, 21, 616, 3307, 1, 1879, 11370, 5, 30, 7408, 976, 82, 296, 233, 333, 3343,
    634, 3343, 16833, 6121, 35, 8135, 5094, 6819, 12, 6300, 10466, 85, 101, 7875, 11957,
    1657, 2071, 166, 5, 7542, 3960, 81, 5862, 522, 1340, 1657, 7875, 10928, 286, 180,
    7875, 708, 5262, 12, 945, 0, 864, 4411, 18551, 12, 44, 14840, 200, 708, 49212, 6,
    34334, 28, 2990, 2772, 115, 7847, 5076, 2916, 4879, 1068, 1, 138, 1, 293, 8997, 1374,
    679, 372, 6323, 20816, 395, 3988, 5300, 2665, 10132, 187, 4443, 1800, 129, 103, 187,
    1045, 8164, 848, 5926, 876, 2684, 345, 61, 3179, 873, 18, 1345, 1800, 2291, 3, 12000,
    28, 21, 2316, 7791, 902, 11576, 5094, 16592, 7875, 634, 491, 1306, 342, 4149, 257, 0,
    156, 1, 57, 3404, 8193, 1, 4003, 10542, 264, 3671, 905, 703, 1948, 23954, 4556, 1384,
    0, 4775, 4, 6, 98, 9062, 1049, 2947, 9128, 806, 1616]

set_option maxHeartbeats 8000000 in
-- Enumerate the independent sets and combine the blocks for each possible row.
set_option maxRecDepth 10000 in
/-- Representative 6 on 20 vertices admits a weight list and two coefficients witnessing
`Blocked` for 6 independent rows of sizes three through six totaling at most 30. They rule out
such rows if each independent six-set is missed by at most one row. -/
theorem blocked20_6 : Blocked core20_6 6 30 := by
  apply of_audits core20_6 6 30 weights20_6 339261 34519 <;> decide +kernel

/-- Adjacency masks of representative 7 in the 20-vertex catalogue (numbered from zero). -/
def core20_7 : Array ℕ :=
  #[2058, 1057, 208, 532737, 541188, 114690, 143364, 299012, 132616, 69904, 534786, 115713,
    541376, 296008, 268336, 141472, 789024, 819520, 221312, 201752]

private def weights20_7 : List ℕ :=
  [0, 41653, 313, 299, 62, 47931, 56, 993, 2, 69, 0, 2, 32, 0, 1631, 1837, 4027, 4296, 189,
    6270, 0, 3774, 2902, 13, 0, 791, 4962, 800, 169, 336, 556, 4502, 9940, 3829, 2809,
    183, 1176, 534, 16996, 6860, 1891, 2, 392, 1988, 1953, 16, 46, 67, 227, 259, 2106,
    4343, 2129, 2, 7980, 10644, 82, 3870, 2730, 11438, 10567, 263, 5256, 2145, 4174,
    14611, 7, 270, 5, 4041, 9869, 1643, 15929, 2010, 6666, 237, 313, 0, 4296, 4343, 183,
    7, 2433, 0, 2710, 2114, 19628, 0, 1837, 3400, 10644, 2830, 0, 86, 637, 37, 12, 5528,
    12337, 43, 2433, 43, 3376, 6225, 182, 16996, 1094, 10267, 6005, 210, 4, 3474, 16336,
    832, 14145, 742, 82, 1, 0, 1, 40, 3376, 13, 3, 1697, 96, 21, 13450, 495, 1759, 2710,
    958, 79, 16, 420, 351, 4650, 1837, 3292, 1779, 4486, 6690, 11943, 23499, 0, 1098, 142,
    1804, 0, 105, 3998, 2891, 1134, 110, 797, 127, 0, 4, 1, 0, 1, 13021, 0, 9976, 1585,
    20202, 2891, 0, 10230, 1637, 820, 6, 11563, 25, 7, 16, 3, 0, 2568, 13793, 17, 10955,
    14, 12381, 1407, 14, 141, 766, 7, 21, 13547, 8545, 442, 1667, 556, 820, 9940, 38,
    9940, 7480, 4470, 9940, 1574, 3210, 13694, 642, 11815, 139, 1579, 8273, 640, 3019,
    4634, 60, 14770, 8009, 9216, 1363, 11858, 147, 15147, 6180, 2809, 1518, 7670, 9869,
    2099, 2624, 2997, 15758, 3130, 4873, 224, 2091, 3843, 288, 2184, 118, 8858, 4486,
    5772, 15758, 10, 14247, 6136, 2099, 19558, 8922, 141, 2025, 72, 7]

set_option maxHeartbeats 8000000 in
-- Enumerate the independent sets and combine the blocks for each possible row.
set_option maxRecDepth 10000 in
/-- Representative 7 on 20 vertices admits a weight list and two coefficients witnessing
`Blocked` for 6 independent rows of sizes three through six totaling at most 30. They rule out
such rows if each independent six-set is missed by at most one row. -/
theorem blocked20_7 : Blocked core20_7 6 30 := by
  apply of_audits core20_7 6 30 weights20_7 342457 35158 <;> decide +kernel

/-- Adjacency masks of representative 8 in the 20-vertex catalogue (numbered from zero). -/
def core20_8 : Array ℕ :=
  #[2058, 1057, 208, 532737, 541188, 299010, 86020, 172036, 132616, 69904, 534786, 300033,
    526944, 279688, 172112, 84128, 819776, 803200, 206880, 201752]

private def weights20_8 : List ℕ :=
  [1, 35507, 11, 141, 4, 39273, 67, 840, 35, 6, 0, 24, 644, 4, 9716, 0, 162, 4276, 1129, 0,
    97, 94, 130, 13, 214, 541, 3797, 2816, 0, 275, 47, 3299, 179, 1401, 12500, 66, 93,
    3206, 1659, 4920, 0, 237, 304, 5827, 0, 1391, 6539, 3520, 25405, 7999, 1, 0, 17159, 0,
    5621, 6827, 24772, 0, 3520, 7606, 200, 21, 222, 2983, 2059, 7, 4245, 1401, 120, 1505,
    14384, 11674, 522, 267, 5869, 3, 3922, 1, 3676, 5046, 5581, 7, 7027, 0, 2564, 3371,
    653, 304, 14, 9964, 7470, 677, 5231, 27, 18, 541, 13, 27, 7744, 7744, 862, 12912, 72,
    17221, 363, 367, 3662, 4385, 2630, 93, 4678, 8596, 1594, 275, 6, 45, 5082, 22077,
    1191, 11886, 9305, 0, 871, 135, 3048, 5231, 0, 309, 74, 63, 407, 1436, 1039, 16732,
    541, 44, 1153, 14, 13926, 14488, 490, 1538, 746, 12, 3533, 265, 65, 3, 11140, 8565,
    97, 3171, 88, 1600, 3702, 630, 3, 5, 5, 2555, 3081, 6, 11220, 11590, 7311, 68, 309,
    457, 3445, 10036, 655, 3964, 10554, 8596, 7, 65, 10, 68, 2205, 334, 376, 379, 3783,
    2736, 5976, 15967, 22, 264, 1200, 11140, 11180, 1149, 13826, 69, 368, 311, 3676, 159,
    4245, 13337, 1431, 3964, 504, 6778, 11972, 307, 13337, 24, 2583, 4065, 1511, 12366,
    1341, 11590, 4095, 73, 2564, 1802, 8352, 4095, 14026, 13433, 630, 11632, 13337, 4065,
    13005, 273, 18440, 2237, 219, 1993, 7002, 104, 653, 1835, 727, 214, 13005, 13337,
    3408, 1671, 3, 119, 1713, 2456, 1253, 1043, 1707, 7052, 9305, 17159]

set_option maxHeartbeats 8000000 in
-- Enumerate the independent sets and combine the blocks for each possible row.
set_option maxRecDepth 10000 in
/-- Representative 8 on 20 vertices admits a weight list and two coefficients witnessing
`Blocked` for 6 independent rows of sizes three through six totaling at most 30. They rule out
such rows if each independent six-set is missed by at most one row. -/
theorem blocked20_8 : Blocked core20_8 6 30 := by
  apply of_audits core20_8 6 30 weights20_8 356622 37991 <;> decide +kernel

/-- Adjacency masks of representative 9 in the 20-vertex catalogue (numbered from zero). -/
def core20_9 : Array ℕ :=
  #[2062, 528417, 532497, 49217, 135204, 73746, 788488, 140032, 35968, 70784, 279296, 69953,
    35346, 278692, 664584, 332040, 166432, 344208, 173120, 16454]

private def weights20_9 : List ℕ :=
  [7655, 71, 50, 209, 260, 50, 169, 12, 66, 2419, 2095, 4303, 102, 46, 126, 372, 1814, 146,
    1096, 3226, 260, 2, 0, 126, 3, 4624, 35, 2251, 209, 1461, 533, 209, 12672, 8841, 1570,
    15727, 300, 1814, 8, 2600, 7655, 2095, 9501, 764, 13618, 3002, 5341, 6628, 8841, 3226,
    3726, 35, 7655, 3, 3, 7655, 126, 7655, 12672, 883, 4970, 4303, 533, 15727, 9501, 4624,
    7655, 1814, 3002, 12672, 430, 279, 9501, 1814, 4624, 12672, 5341, 4, 496, 7, 88, 5341,
    2600, 12672, 346, 18163, 30, 5341, 12672, 1096, 15727, 7655, 1096, 12672, 3726, 12672,
    9501, 2251, 35, 62, 1570, 1814, 4624, 126, 181, 13618, 883, 4624, 2251, 430, 19519,
    3726, 1096, 7655, 43, 8, 0, 10972, 169, 616, 1570, 57, 300, 300, 242, 10972, 15727,
    8841, 19519, 181, 3226, 711, 13618, 6628, 8841, 6628, 7655, 6628, 4624, 3226, 883,
    2095, 3726, 102, 883, 12672, 260, 8841, 18163, 883, 209, 6168, 6628, 2251, 260, 3726,
    372, 883, 4624, 260, 6168, 50, 346, 1265, 5341, 3726, 10972, 32310, 6168, 5341, 7655,
    2600, 1265, 10, 6628, 6628, 3002, 883, 8841, 71, 3726, 1814, 10972, 10972, 883, 0,
    300, 883, 1814, 57, 3726, 883, 15727, 260, 19519, 7655, 7655, 7655, 1814, 7655, 2251,
    260, 1570, 533, 1096, 126, 5739, 533, 3002, 35, 7655, 2, 15727, 8841, 2095, 18163,
    7655, 616, 7655, 2095, 4303, 146, 82, 3726, 764, 6628, 102, 15727]

set_option maxHeartbeats 8000000 in
-- Enumerate the independent sets and combine the blocks for each possible row.
set_option maxRecDepth 10000 in
/-- Representative 9 on 20 vertices admits a weight list and two coefficients witnessing
`Blocked` for 6 independent rows of sizes three through six totaling at most 30. They rule out
such rows if each independent six-set is missed by at most one row. -/
theorem blocked20_9 : Blocked core20_9 6 30 := by
  apply of_audits core20_9 6 30 weights20_9 353678 37402 <;> decide +kernel

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
