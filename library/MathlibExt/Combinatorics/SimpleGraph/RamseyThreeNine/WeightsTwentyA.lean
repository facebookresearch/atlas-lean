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

/-- Adjacency masks of representative 0 in the 20-vertex catalogue (numbered from zero). -/
def core20_0 : Array ℕ :=
  #[14, 20545, 24609, 589953, 526080, 135236, 40994, 278792, 37008, 141328, 329744, 38400,
    526626, 328260, 589958, 657728, 156680, 360992, 664704, 315416]

private def weights20_0 : List ℕ :=
  [2864, 0, 0, 547, 410, 11, 0, 632, 5, 4, 19, 4915, 1297, 1252, 784, 10852, 1297, 3685, 207,
    7571, 382, 2864, 473, 24838, 2, 15, 3, 2, 12090, 1123, 7571, 8744, 1394, 9741, 9741,
    49, 1553, 4742, 8744, 3961, 55, 17964, 6796, 7571, 297, 6101, 307, 4742, 7571, 5282,
    6101, 4, 13, 0, 1, 0, 1794, 1252, 2308, 5, 4742, 1998, 609, 30, 87, 286, 9741, 17329,
    9741, 6101, 7849, 0, 17964, 3, 5, 0, 0, 297, 14, 12090, 37, 4742, 18623, 1123, 2072,
    410, 20013, 19, 2571, 33, 1394, 3191, 144, 491, 1669, 1, 1008, 2864, 7571, 1, 4256,
    355, 567, 4742, 25749, 5476, 842, 6796, 7304, 5885, 3961, 16125, 5885, 23, 9, 15555,
    2, 1, 1445, 266, 55, 51, 473, 3429, 6796, 756, 6796, 3191, 55, 5282, 4, 1207, 8435,
    3191, 12090, 1345, 4, 3685, 2308, 9741, 5, 5476, 230, 704, 729, 108, 94, 7045, 4742,
    410, 8137, 2969, 9741, 32, 179, 73, 97, 239, 22295, 8744, 10852, 8744, 1252, 63, 230,
    1165, 368, 905, 4574, 4574, 3308, 17964, 55, 297, 2148, 14, 368, 10469, 3820, 842,
    6796, 3191, 1252, 101, 214, 1394, 76, 17964, 10098, 4742, 7849, 6101, 1445, 7045,
    7571, 1553, 5885, 1252, 4742, 16125, 6101, 6556, 4106, 6796, 1008, 5282, 10852, 1730,
    6796, 8137, 13469, 8435, 307, 5282, 1252, 1860, 973, 12533, 2571, 3078, 6101, 1860,
    2072, 1008, 905, 5476, 973, 609, 3308, 425, 2072, 17329, 5282, 23113, 3961, 3555,
    9741, 8744, 7849, 5476]

set_option maxHeartbeats 8000000 in
-- Enumerate the independent sets and combine the blocks for each possible row.
set_option maxRecDepth 10000 in
/-- Representative 0 on 20 vertices admits a weight list and two coefficients witnessing
`Blocked` for 6 independent rows of sizes three through six totaling at most 30. They rule out
such rows if each independent six-set is missed by at most one row. -/
theorem blocked20_0 : Blocked core20_0 6 30 := by
  apply of_audits core20_0 6 30 weights20_0 325445 31756 <;> decide +kernel

/-- Adjacency masks of representative 1 in the 20-vertex catalogue (numbered from zero). -/
def core20_1 : Array ℕ :=
  #[14, 147473, 278561, 559105, 262242, 135188, 524688, 133696, 140352, 533632, 267008, 82056,
    99360, 99072, 559110, 290824, 800768, 786850, 230420, 213576]

private def weights20_1 : List ℕ :=
  [10, 4, 87, 12081, 0, 0, 0, 0, 0, 13802, 32, 8993, 0, 1, 0, 0, 0, 197, 16, 0, 0, 1, 1, 3,
    0, 24, 0, 755, 0, 4073, 355, 0, 0, 22, 1, 24, 62, 6, 0, 4, 0, 0, 0, 0, 11121, 60, 31,
    1354, 1, 15487, 0, 0, 410, 2761, 9629, 0, 1650, 7298, 14515, 1913, 1246, 2, 0, 750, 0,
    3527, 1, 4, 144, 186, 0, 2374, 12479, 96, 1393, 83, 3929, 388, 1, 0, 2478, 15940,
    1383, 5, 3790, 4687, 0, 1, 14993, 93, 57, 0, 562, 5611, 5611, 1662, 673, 2616, 284,
    747, 1580, 8338, 73, 25, 1083, 3177, 11865, 1111, 247, 6481, 57, 5259, 8072, 134, 183,
    4687, 13459, 5037, 39347, 11446, 4912, 6718, 70, 4177, 2644, 7759, 16584, 16703, 2862,
    15, 14993, 2781, 144, 4603, 503, 247, 6504, 1, 4505, 16703, 9734, 2138, 1155, 10386,
    11994, 5037, 4346, 395, 6096, 19783, 3054, 7298, 364, 6990, 2281, 678, 12081, 21, 1,
    1, 624, 18475, 284, 4361, 505, 178, 11570, 13, 5, 0, 13218, 28, 17, 0, 3166, 1786,
    9322, 4876, 14886, 149, 160, 8130, 183, 1378, 16465, 7843, 4876, 1334, 5055, 783, 42,
    14205, 42, 10018, 49, 4, 14886, 6, 10, 2357, 21336, 7566, 4377, 8368, 378, 3777, 73,
    12, 14, 6, 38, 1, 3527, 833, 90, 1906, 4687, 9734, 13802, 1845, 769, 6481, 5880, 1378,
    7787, 11121, 17007, 11994, 348, 2761, 42, 4721, 2862, 42, 7566, 11201, 3054, 22847,
    7566, 652, 2374, 3166, 11994, 9322, 10386, 3306, 2225, 4912, 866, 3282, 14993, 19926]

set_option maxHeartbeats 8000000 in
-- Enumerate the independent sets and combine the blocks for each possible row.
set_option maxRecDepth 10000 in
/-- Representative 1 on 20 vertices admits a weight list and two coefficients witnessing
`Blocked` for 6 independent rows of sizes three through six totaling at most 30. They rule out
such rows if each independent six-set is missed by at most one row. -/
theorem blocked20_1 : Blocked core20_1 6 30 := by
  apply of_audits core20_1 6 30 weights20_1 346411 35949 <;> decide +kernel

/-- Adjacency masks of representative 2 in the 20-vertex catalogue (numbered from zero). -/
def core20_2 : Array ℕ :=
  #[14, 589953, 86017, 172033, 5440, 9024, 526384, 22530, 294960, 136224, 25104, 295104,
    524948, 328744, 656516, 592136, 172038, 344584, 665856, 315458]

private def weights20_2 : List ℕ :=
  [13786, 2, 25423, 8, 7750, 8, 45, 111, 67, 8034, 28, 58, 18387, 1281, 624, 1, 1, 4, 4356,
    28, 45, 1648, 12828, 6023, 11108, 560, 6, 7750, 14, 2449, 4516, 4054, 5216, 9618, 177,
    2932, 363, 9, 1236, 204, 8950, 22820, 4202, 43, 4054, 6956, 4202, 42, 351, 2, 10715,
    11108, 197, 451, 485, 80, 3266, 212, 143, 183, 7, 212, 7, 16, 3639, 1109, 9618, 1648,
    6956, 4054, 31, 107, 7, 20, 1, 1, 2539, 960, 245, 5407, 485, 2362, 2632, 75, 137, 29,
    326, 3639, 1070, 5216, 6710, 8634, 405, 3, 1109, 315, 39, 6, 832, 2632, 22013, 19760,
    2828, 1836, 7750, 5605, 5216, 1, 3151, 5216, 17110, 7211, 18387, 1, 2279, 11108, 8,
    774, 18387, 1836, 13, 7750, 67, 228, 3, 228, 17, 451, 4202, 8950, 9618, 3151, 34, 624,
    2046, 6710, 1236, 6710, 24, 212, 107, 24, 405, 12375, 747, 3, 2279, 3386, 8328, 2632,
    54, 38, 601, 75, 5216, 9971, 1281, 11108, 1590, 12, 670, 3, 11108, 3266, 99, 16, 3639,
    3772, 1648, 11108, 7750, 8950, 6710, 183, 580, 22820, 1534, 624, 8634, 99, 6710, 3151,
    1648, 12828, 485, 1903, 8034, 9971, 326, 2932, 485, 2632, 747, 13786, 5407, 12828,
    802, 1836, 2279, 580, 13786, 2539, 5810, 2279, 17737, 3386, 11108, 3266, 13786, 960,
    23657, 6023, 1150, 3039, 894, 15358, 670, 9618, 485, 7476, 405, 236, 832, 15358, 4202,
    1590, 9971, 5216, 351, 315, 485, 601, 5216, 263, 3639, 6710, 12375, 9618, 5216, 26355]

set_option maxHeartbeats 8000000 in
-- Enumerate the independent sets and combine the blocks for each possible row.
set_option maxRecDepth 10000 in
/-- Representative 2 on 20 vertices admits a weight list and two coefficients witnessing
`Blocked` for 6 independent rows of sizes three through six totaling at most 30. They rule out
such rows if each independent six-set is missed by at most one row. -/
theorem blocked20_2 : Blocked core20_2 6 30 := by
  apply of_audits core20_2 6 30 weights20_2 350753 36817 <;> decide +kernel

/-- Adjacency masks of representative 3 in the 20-vertex catalogue (numbered from zero). -/
def core20_3 : Array ℕ :=
  #[38, 264449, 135297, 664576, 803328, 43009, 610304, 68612, 41474, 69904, 49288, 135330,
    264772, 278824, 140368, 394528, 393920, 116748, 110610, 88]

private def weights20_3 : List ℕ :=
  [45376, 105, 51, 3, 0, 2, 0, 85, 0, 0, 10483, 180, 0, 4, 0, 7, 0, 0, 0, 1209, 3361, 5, 10,
    11, 2, 2060, 779, 13, 1836, 10004, 6733, 133, 0, 3301, 24694, 1849, 1, 1, 1544, 3,
    2362, 18, 33, 16090, 65, 3560, 12825, 1479, 9685, 3522, 116, 1, 2422, 1, 8032, 10, 36,
    10751, 19194, 3127, 154, 2931, 3277, 3677, 2396, 174, 7555, 1240, 5644, 15917, 191,
    22, 5425, 2, 2230, 12917, 9, 1, 1062, 2, 199, 8, 1074, 3061, 3560, 414, 25, 3771,
    1077, 859, 1690, 5603, 83, 3535, 21383, 2688, 86, 23650, 406, 75, 10004, 4, 0, 185,
    11934, 22, 1158, 0, 12020, 7005, 4038, 1386, 187, 8090, 1589, 2910, 105, 11553, 13982,
    14185, 64, 5644, 16620, 1121, 3966, 2198, 2286, 9, 29, 3196, 30, 3, 7, 14, 9077, 296,
    2001, 21383, 209, 52, 6, 10040, 15521, 7005, 10751, 272, 149, 284, 10828, 1790, 811,
    2650, 1790, 110, 22327, 13932, 10946, 16620, 1745, 429, 2, 3, 177, 1764, 15409, 3,
    3254, 213, 5, 6087, 44, 15, 3385, 2303, 149, 5, 6781, 29, 238, 328, 249, 964, 3361,
    6954, 1, 58, 17, 17, 96, 84, 467, 865, 12825, 283, 18, 15299, 1, 900, 1, 13733, 9012,
    2747, 1660, 13295, 121, 4355, 2379, 103, 8662, 28, 8356, 5405, 15, 17, 10674, 274, 25,
    2286, 1113, 472, 2747, 436, 365, 5830, 9343, 2650, 12416, 19125, 14, 3, 2547, 1764,
    177, 12327, 2529, 265, 11, 9650, 4387, 2206, 12917, 667, 12917, 10828, 1039, 204,
    13391, 11105, 12416, 19826, 865, 5830]

set_option maxHeartbeats 8000000 in
-- Enumerate the independent sets and combine the blocks for each possible row.
set_option maxRecDepth 10000 in
/-- Representative 3 on 20 vertices admits a weight list and two coefficients witnessing
`Blocked` for 6 independent rows of sizes three through six totaling at most 30. They rule out
such rows if each independent six-set is missed by at most one row. -/
theorem blocked20_3 : Blocked core20_3 6 30 := by
  apply of_audits core20_3 6 30 weights20_3 340167 34700 <;> decide +kernel

/-- Adjacency masks of representative 4 in the 20-vertex catalogue (numbered from zero). -/
def core20_4 : Array ℕ :=
  #[76, 176, 5633, 6401, 74754, 165890, 311297, 548866, 132616, 67844, 540948, 270888, 311308,
    166032, 70848, 536672, 672272, 336160, 661568, 361600]

private def weights20_4 : List ℕ :=
  [37747, 42, 350, 159, 103, 18373, 236, 21219, 646, 12819, 60, 12819, 40, 1191, 2826, 12819,
    7744, 212, 1327, 1108, 183, 6019, 694, 4850, 74, 3383, 33, 5403, 580, 11506, 13, 26,
    3264, 14804, 6239, 831, 926, 219, 3769, 9963, 1376, 11506, 20469, 3037, 170, 3148,
    4199, 190, 5027, 520, 1707, 3907, 12819, 2630, 8028, 5601, 694, 12365, 64, 12365,
    4850, 2930, 5403, 20, 2447, 8322, 3907, 30, 7, 3769, 435, 926, 107, 3907, 8322, 3037,
    16492, 3037, 3769, 3769, 133, 1707, 3769, 16492, 1191, 11099, 1149, 8943, 8028, 9963,
    802, 559, 2930, 338, 1108, 520, 6239, 17724, 7744, 2044, 6239, 5403, 1770, 1972, 7206,
    350, 720, 3037, 559, 6239, 12819, 3037, 1707, 2119, 926, 2044, 16492, 8322, 3148,
    2447, 11928, 1069, 1902, 390, 1902, 4353, 2044, 1589, 123, 272, 30, 3037, 52, 5027, 3,
    3907, 12819, 559, 350, 6951, 1235, 1149, 22, 12819, 802, 20, 33, 1069, 1647, 204, 58,
    148, 363, 29, 1031, 22803, 3907, 1235, 5601, 99, 670, 6468, 64, 48, 802, 1647, 3907,
    14280, 11506, 9963, 282, 111, 227, 148, 3037, 128, 893, 9271, 2930, 9963, 4850, 111,
    263, 11099, 2630, 236, 623, 13, 773, 8028, 435, 1235, 7744, 3037, 502, 142, 12365,
    831, 773, 15909, 7206, 520, 7744, 3383, 5212, 18373, 6951, 1770, 6239, 5403, 1235,
    2361, 3769, 5601, 1647, 540, 12819, 1589, 30, 1031, 1108, 263, 540, 376, 338, 3264,
    1478, 540, 4678, 12365, 219, 435, 670, 3148, 601, 27300, 2361, 694, 6239, 467]

set_option maxHeartbeats 8000000 in
-- Enumerate the independent sets and combine the blocks for each possible row.
set_option maxRecDepth 10000 in
/-- Representative 4 on 20 vertices admits a weight list and two coefficients witnessing
`Blocked` for 6 independent rows of sizes three through six totaling at most 30. They rule out
such rows if each independent six-set is missed by at most one row. -/
theorem blocked20_4 : Blocked core20_4 6 30 := by
  apply of_audits core20_4 6 30 weights20_4 336337 33934 <;> decide +kernel

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
