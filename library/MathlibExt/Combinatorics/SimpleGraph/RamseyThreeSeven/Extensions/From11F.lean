/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Profiles

/-!
Extension certificates for the first-row partitions of this 11-vertex core.
-/

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate

open Finset

/-- Checked extensions starting with one of the listed rows of the 11-vertex core. -/
@[expose] public def partFrom11FA : Part preparedFrom11F 13 c16 where
  keys := [10, 15, 24, 25, 33, 34, 72, 76, 88, 132, 136, 160, 164, 272, 288, 289, 293, 448,
    452, 514, 536, 648, 650, 672, 704, 712, 1026, 1027, 1057, 1059, 1280, 1296, 1552, 1554]
  entries := [⟨[672, 289, 88, 15], 34, #[2, 0, 6, 13, 7, 14, 12, 10, 11, 9, 1, 15, 5, 4, 3, 8]⟩,
   ⟨[544, 293, 88, 15], 11, #[4, 1, 11, 13, 6, 14, 10, 2, 7, 9, 5, 15, 3, 12, 0, 8]⟩,
   ⟨[538, 272, 164, 15], 11, #[1, 4, 13, 11, 14, 6, 2, 10, 9, 7, 5, 15, 3, 0, 12, 8]⟩,
   ⟨[530, 336, 164, 15], 34, #[0, 2, 13, 6, 14, 7, 10, 12, 9, 11, 1, 15, 5, 3, 4, 8]⟩,
   ⟨[600, 544, 261, 15], 21, #[6, 0, 13, 11, 5, 9, 10, 2, 8, 14, 4, 15, 3, 1, 12, 7]⟩,
   ⟨[592, 546, 261, 15], 7, #[10, 4, 13, 1, 11, 9, 8, 0, 7, 14, 12, 15, 3, 5, 2, 6]⟩,
   ⟨[1570, 576, 261, 15], 19, #[7, 4, 13, 3, 1, 9, 10, 2, 6, 15, 14, 12, 5, 0, 11, 8]⟩,
   ⟨[1568, 584, 261, 15], 19, #[7, 0, 13, 11, 1, 9, 10, 2, 8, 12, 14, 15, 5, 4, 3, 6]⟩,
   ⟨[522, 420, 272, 15], 21, #[0, 6, 11, 13, 9, 5, 2, 10, 14, 8, 4, 15, 1, 12, 3, 7]⟩,
   ⟨[522, 416, 273, 15], 7, #[5, 10, 2, 13, 8, 12, 0, 9, 15, 6, 11, 14, 4, 1, 3, 7]⟩,
   ⟨[1058, 704, 321, 15], 8, #[3, 2, 10, 1, 0, 12, 14, 11, 9, 8, 13, 15, 5, 4, 7, 6]⟩,
   ⟨[1058, 576, 325, 15], 20, #[7, 4, 13, 3, 1, 9, 15, 2, 6, 10, 14, 12, 11, 0, 5, 8]⟩,
   ⟨[1297, 522, 384, 15], 19, #[4, 7, 3, 13, 9, 1, 2, 10, 15, 6, 14, 12, 0, 5, 11, 8]⟩,
   ⟨[1041, 650, 384, 15], 20, #[4, 7, 3, 13, 9, 1, 2, 15, 10, 6, 14, 12, 0, 11, 5, 8]⟩,
   ⟨[1296, 522, 388, 15], 19, #[0, 7, 11, 13, 9, 1, 2, 10, 12, 8, 14, 15, 4, 5, 3, 6]⟩,
   ⟨[1041, 642, 448, 15], 8, #[2, 3, 1, 10, 12, 0, 11, 14, 8, 9, 13, 15, 4, 5, 7, 6]⟩]
  valid := by decide +kernel

/-- Checked extensions starting with one of the listed rows of the 11-vertex core. -/
@[expose] public def partFrom11FB : Part preparedFrom11F 13 c16 where
  keys := [3, 6, 7, 9, 14, 17, 18, 26, 35, 36, 38, 39, 68, 69, 130, 138, 140, 192, 196,
    204, 261, 292, 321, 324, 325, 384, 388, 416, 522, 528, 546, 592, 642, 1040, 1041, 1058,
    1297, 1312, 1536, 1568, 1570]
  entries := [⟨[600, 544, 325, 7], 11, #[4, 0, 11, 3, 5, 10, 14, 2, 8, 15, 6, 9, 12, 1, 13, 7]⟩,
   ⟨[1568, 584, 325, 7], 20, #[7, 0, 13, 5, 1, 9, 15, 2, 8, 12, 14, 10, 11, 4, 3, 6]⟩]
  valid := by decide +kernel

/-- Checked extensions starting with one of the listed rows of the 11-vertex core. -/
@[expose] public def partFrom11FC : Part preparedFrom11F 13 c16 where
  keys := [5, 11, 12, 13, 19, 27, 37, 65, 73, 77, 80, 81, 89, 134, 142, 162, 166, 200, 257,
    260, 273, 320, 336, 337, 420, 520, 530, 538, 544, 576, 584, 600, 640, 674, 1025, 1042,
    1043, 1056, 1281, 1313, 1538]
  entries := [⟨[650, 420, 272, 11], 11, #[0, 4, 3, 11, 10, 5, 2, 14, 15, 8, 6, 9, 1, 13, 12, 7]⟩,
   ⟨[1296, 650, 388, 11], 20, #[0, 7, 5, 13, 9, 1, 2, 15, 12, 8, 14, 10, 4, 11, 3, 6]⟩,
   ⟨[642, 320, 39, 27], 9, #[1, 13, 4, 3, 6, 5, 11, 9, 12, 8, 7, 15, 14, 0, 2, 10]⟩,
   ⟨[640, 321, 39, 27], 9, #[13, 1, 3, 4, 5, 6, 9, 11, 8, 12, 7, 14, 15, 2, 0, 10]⟩]
  valid := by decide +kernel

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate
