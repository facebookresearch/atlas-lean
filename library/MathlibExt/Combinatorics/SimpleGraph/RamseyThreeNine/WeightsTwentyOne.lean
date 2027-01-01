/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.WeightedObstruction

/-!
# Weights for 21-vertex cores

Each list assigns weights in the order of the independent six-sets returned by `indeps`.
The four row sizes are checked separately. The local recursion and heartbeat allowances
cover the enumeration of the independent sets and the arithmetic on the weight blocks.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine

/-- Adjacency masks of representative 0 in the 21-vertex catalogue (numbered from zero). -/
def core21_0 : Array ℕ :=
  #[4152, 612, 402, 11265, 1065029, 1065091, 328722, 165924, 329220, 166146, 1081672, 1573512,
    1769473, 1409032, 720944, 534144, 28992, 283264, 663872, 317440, 15408]

private def weights21_0 : List ℕ :=
  [10259, 6348, 10259, 9099, 1183, 1334, 11567, 6348, 453, 1334, 5630, 6348, 511, 402, 4994,
    825, 1504, 732, 1912, 453, 511, 249, 356, 2741, 1049, 6348, 1049, 1334, 3928, 13042,
    4994, 1049, 16580, 1696, 8070, 1049, 1183, 11567, 576, 732, 3484, 3090, 1183, 1183,
    3484, 13042, 9099, 3090, 5630, 1334, 2431, 2431, 3484, 4429, 221, 280, 931, 2431,
    3928, 8070, 1696, 1504, 649, 2741, 1504, 5630, 4429, 4429, 5630, 3090, 1912, 7158,
    1334, 1912, 3484, 1696, 1334, 10259, 1504, 13042, 1049, 1912, 1504, 3484, 6348, 1504,
    4994, 931, 1049, 732, 6348, 732, 1049, 2156, 6348, 3928, 576, 1696, 9099, 1912, 4994,
    4429, 3484, 1049, 1334, 931, 2741, 2156, 1912, 2156, 6348, 4429, 356, 649, 1504, 4429,
    4994, 11567, 3090, 1696, 825, 453, 4994, 4429, 1504, 4994, 2156, 1912, 649, 249, 8070,
    1912, 1696, 2431, 2431, 825, 1183, 18694, 1334, 11567, 2156, 1183, 1183, 3090, 3484,
    4429, 3090, 1504, 1183, 1504, 5630, 1504, 931, 10259, 4429, 9099, 2431, 2156, 221,
    10259, 1183, 356, 16580, 1912, 649, 3090, 576, 2431, 5630, 4994, 18694, 1183, 649,
    13042, 3484, 1334, 11567, 732, 3484, 2156, 1504, 3928, 453, 576, 10259, 2741, 249,
    1049, 95, 1334, 8070, 576, 16580, 280, 931, 931, 511, 3090, 280, 154, 3484, 1049,
    1912, 4429, 2741, 8070, 11567, 3928, 3928, 3928, 7158, 3484, 1696, 3090, 3928, 1049,
    3928, 1504, 4429, 4429, 2741, 1334, 4429, 2156, 3928, 8070, 3928, 3928, 2431, 2156,
    5630, 1696, 3484, 4994, 3484, 3928, 4429, 5630, 5630, 2156, 5630, 1696, 4994, 4994,
    3928, 3484, 3090, 3484, 2741, 4994, 3090, 2431, 3090, 6348, 3928, 2156, 3090, 10259,
    4429, 1183, 3090, 1183, 3928, 5630, 2741, 453, 2156, 649, 5630, 4429, 6348, 9099, 576,
    402]

set_option maxHeartbeats 8000000 in
-- Enumerate the independent sets and combine the blocks for each possible row.
set_option maxRecDepth 10000 in
/-- Representative 0 on 21 vertices admits a weight list and two coefficients witnessing
`Blocked` for 5 independent rows of sizes three through six totaling at most 24. They rule out
such rows if each independent six-set is missed by at most one row. -/
theorem blocked21_0 : Blocked core21_0 5 24 := by
  apply of_audits core21_0 5 24 weights21_0 407295 43187 <;> decide +kernel

/-- Adjacency masks of representative 1 in the 21-vertex catalogue (numbered from zero). -/
def core21_1 : Array ℕ :=
  #[8360, 2372, 16930, 5185, 1081728, 425989, 458762, 788497, 659474, 1712132, 1851400,
    168066, 329992, 311809, 205828, 534576, 1593408, 19296, 13536, 100224, 67088]

private def weights21_1 : List ℕ :=
  [1380, 202, 15208, 3603, 528, 2514, 1754, 69, 257, 6566, 8347, 2514, 327, 3603, 257, 4063,
    202, 202, 7403, 1754, 69, 69, 159, 257, 77, 24578, 43, 7403, 1224, 1380, 16, 257, 69,
    257, 757, 21799, 125, 5823, 257, 179, 17147, 1224, 5823, 2230, 596, 3196, 4063, 111,
    125, 17147, 69, 1085, 125, 141, 179, 1754, 2230, 10611, 15208, 5165, 369, 4063, 202,
    23, 8347, 2230, 2230, 54, 61, 61, 228, 2514, 10611, 528, 1380, 854, 6566, 87, 10611,
    141, 416, 87, 2514, 14, 3603, 1556, 7403, 1380, 8347, 7403, 5823, 48, 61, 141, 159,
    1085, 141, 528, 416, 27712, 2230, 596, 1380, 1978, 2514, 2834, 5165, 5823, 13489, 854,
    202, 1224, 1224, 77, 7403, 3196, 1754, 13489, 672, 10611, 1085, 61, 757, 4063, 5165,
    5165, 416, 125, 3196, 159, 5823, 5823, 7403, 1978, 15208, 854, 159, 2230, 43, 54,
    1380, 11963, 5823, 4063, 528, 10611, 1380, 1754, 1380, 963, 1085, 1556, 1085, 757,
    5165, 757, 6566, 19334, 17147, 5165, 2514, 469, 1978, 38, 17147, 5823, 15208, 1754,
    87, 1978, 327, 1085, 2834, 2230, 111, 9411, 2514, 1556, 3603, 1380, 2834, 179, 17147,
    1978, 1978, 672, 327, 469, 17147, 5823, 9411, 8347, 5165, 4063, 469, 61, 528, 15208,
    2834, 2230, 179, 159, 3603, 672, 98, 14, 416, 98, 5823, 854, 111, 202, 596, 69, 141,
    1978, 61, 15208, 257, 98, 77, 111, 4063, 21799, 7, 1754, 596, 4581, 290, 2230, 1224,
    528, 528, 87, 26, 141, 10611, 1978, 369, 2230, 228, 3603, 5165, 596, 43, 228, 3603,
    10611, 125, 2834, 963, 528, 854, 2514, 159, 257, 2230, 6566, 528, 416, 757, 8347, 757,
    1380, 1754, 2834, 7, 4581, 11963, 15208, 111, 1224, 757, 3196, 5165, 17147, 528, 2514,
    125, 2230, 4063, 19334, 1556, 10611, 8347, 11963]

set_option maxHeartbeats 8000000 in
-- Enumerate the independent sets and combine the blocks for each possible row.
set_option maxRecDepth 10000 in
/-- Representative 1 on 21 vertices admits a weight list and two coefficients witnessing
`Blocked` for 5 independent rows of sizes three through six totaling at most 24. They rule out
such rows if each independent six-set is missed by at most one row. -/
theorem blocked21_1 : Blocked core21_1 5 24 := by
  apply of_audits core21_1 5 24 weights21_1 406485 43017 <;> decide +kernel

/-- Adjacency masks of representative 2 in the 21-vertex catalogue (numbered from zero). -/
def core21_2 : Array ℕ :=
  #[524358, 262281, 12545, 17922, 32992, 2832, 1376273, 1638418, 1311780, 1703976, 657672,
    1061920, 411652, 362500, 626696, 1204240, 155840, 103936, 536898, 280193, 35776]

private def weights21_2 : List ℕ :=
  [292, 88, 6, 13566, 599, 3214, 418, 675, 5857, 968, 203, 203, 7445, 371, 229, 1388, 5194,
    9465, 418, 292, 112, 17246, 180, 99, 1764, 160, 859, 15296, 968, 471, 5194, 5857,
    8394, 2528, 859, 968, 471, 21, 5857, 329, 1989, 7445, 1388, 5194, 329, 968, 3214, 968,
    471, 762, 229, 1564, 54, 599, 99, 371, 19444, 531, 1231, 5857, 599, 968, 259, 968,
    531, 142, 12032, 4607, 112, 2528, 112, 43, 21, 6603, 3214, 11, 2851, 675, 54, 1764,
    34, 329, 69, 8, 1231, 292, 13, 599, 3624, 1564, 675, 160, 1564, 15296, 418, 126, 30,
    859, 762, 18, 762, 10, 1764, 142, 142, 1564, 34, 3624, 1564, 112, 968, 160, 203, 7445,
    61, 6, 10671, 1092, 762, 142, 5194, 15296, 203, 180, 1764, 1092, 21924, 675, 531,
    5194, 2528, 1564, 15296, 859, 1564, 5194, 3624, 1092, 10671, 2528, 3214, 4607, 418,
    126, 203, 43, 5857, 10671, 762, 599, 762, 4607, 4607, 8394, 1989, 2242, 1989, 17246,
    4086, 675, 112, 99, 15296, 2851, 329, 599, 69, 1764, 1388, 9465, 1764, 229, 599, 1231,
    19444, 3214, 7445, 1989, 12032, 3624, 1564, 2851, 4607, 5194, 17246, 1764, 418, 112,
    8394, 5857, 859, 69, 418, 599, 3624, 5857, 2528, 10671, 371, 5194, 4086, 13566, 2242,
    1092, 88, 99, 9465, 3214, 1564, 12032, 675, 13566, 968, 2242, 859, 1989, 968, 2528,
    30, 112, 5857, 259, 19444, 1989, 762, 259, 1231, 4086, 1989, 4607, 1092, 203, 54, 61,
    1231, 5857, 3624, 859, 34, 11, 859, 229, 2242, 9465, 180, 471, 4086, 3214, 3214,
    10671, 10671, 99, 3624, 1388, 9465, 2242, 2528, 12032, 5857, 292, 8394, 7445, 15296,
    19444, 5194, 19444, 3624, 6603, 5194, 6603, 15296, 259, 2528, 1388, 15296, 3214, 1989,
    15296, 1388, 180, 3624, 4607, 6603, 5194, 2851, 15296]

set_option maxHeartbeats 8000000 in
-- Enumerate the independent sets and combine the blocks for each possible row.
set_option maxRecDepth 10000 in
/-- Representative 2 on 21 vertices admits a weight list and two coefficients witnessing
`Blocked` for 5 independent rows of sizes three through six totaling at most 24. They rule out
such rows if each independent six-set is missed by at most one row. -/
theorem blocked21_2 : Blocked core21_2 5 24 := by
  apply of_audits core21_2 5 24 weights21_2 416736 45153 <;> decide +kernel

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
