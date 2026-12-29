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
@[expose] public def partFrom11GA : Part preparedFrom11G 13 c16 where
  keys := [5, 6, 7, 10, 17, 24, 25, 34, 36, 38, 40, 41, 43, 65, 66, 68, 69, 80, 81, 85,
    129, 131, 138, 145, 192, 195, 209, 260, 261, 272, 276, 277, 281, 297, 514, 518, 548, 576,
    580, 582, 642, 706, 772, 800, 1032, 1056, 1104, 1152, 1160, 1176, 1288, 1320, 1536, 1568,
    1664, 1728, 1824]
  entries := [⟨[1824, 1216, 69, 41], 12, #[3, 1, 5, 4, 0, 14, 13, 8, 10, 11, 15, 6, 7, 2, 12, 9]⟩,
   ⟨[1568, 1232, 69, 41], 18, #[4, 0, 3, 5, 10, 13, 14, 11, 1, 9, 15, 7, 6, 12, 2, 8]⟩,
   ⟨[1312, 1216, 69, 43], 22, #[9, 11, 4, 10, 0, 15, 13, 7, 6, 1, 14, 12, 5, 3, 2, 8]⟩,
   ⟨[1728, 800, 273, 131], 12, #[3, 4, 0, 1, 5, 8, 10, 14, 13, 15, 11, 6, 7, 2, 12, 9]⟩,
   ⟨[1664, 804, 273, 131], 18, #[4, 5, 10, 0, 3, 11, 1, 13, 14, 15, 9, 7, 6, 12, 2, 8]⟩]
  valid := by decide +kernel

/-- Checked extensions starting with one of the listed rows of the 11-vertex core. -/
@[expose] public def partFrom11GB : Part preparedFrom11G 13 c16 where
  keys := [3, 9, 11, 20, 21, 33, 35, 37, 39, 42, 67, 70, 71, 84, 130, 136, 137, 139, 144,
    152, 153, 193, 194, 208, 257, 264, 265, 273, 280, 288, 289, 292, 293, 296, 516, 544, 546,
    550, 578, 640, 704, 768, 804, 1040, 1048, 1064, 1088, 1168, 1216, 1232, 1280, 1296, 1304,
    1312, 1600, 1792]
  entries := [⟨[1728, 1312, 81, 35], 12, #[3, 5, 1, 0, 4, 13, 14, 10, 8, 11, 15, 7, 6, 2, 12, 9]⟩,
   ⟨[1600, 1320, 81, 35], 18, #[4, 3, 0, 10, 5, 14, 13, 1, 11, 9, 15, 6, 7, 12, 2, 8]⟩,
   ⟨[1312, 1216, 85, 35], 22, #[9, 4, 11, 0, 10, 13, 15, 6, 7, 1, 14, 5, 12, 2, 3, 8]⟩,
   ⟨[1824, 704, 261, 137], 12, #[3, 0, 4, 5, 1, 10, 8, 13, 14, 15, 11, 7, 6, 2, 12, 9]⟩,
   ⟨[1792, 706, 261, 137], 18, #[4, 10, 5, 3, 0, 1, 11, 14, 13, 15, 9, 6, 7, 12, 2, 8]⟩,
   ⟨[800, 704, 277, 137], 22, #[9, 0, 10, 4, 11, 6, 7, 13, 15, 14, 1, 5, 12, 3, 2, 8]⟩,
   ⟨[800, 704, 273, 139], 22, #[9, 10, 0, 11, 4, 7, 6, 15, 13, 14, 1, 12, 5, 2, 3, 8]⟩]
  valid := by decide +kernel

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate
