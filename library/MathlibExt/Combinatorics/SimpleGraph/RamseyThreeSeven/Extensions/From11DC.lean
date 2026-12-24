/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Profiles

/-!
Extension certificates for part 3 of 3 from the 11-vertex core.
-/

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate

open Finset

/-- Checked extensions starting with one of the listed rows of the 11-vertex core. -/
@[expose] public def partFrom11DC : Part preparedFrom11D 13 c16 where
  keys := [5, 20, 21, 26, 29, 33, 81, 82, 83, 98, 99, 130, 132, 136, 144, 146, 258, 266,
    288, 292, 322, 352, 354, 384, 386, 396, 513, 515, 524, 545, 546, 768, 778, 1028, 1041,
    1060, 1088, 1105, 1120, 1216, 1232]
  entries := [⟨[448, 99, 27, 5], 18, #[14, 10, 0, 2, 7, 8, 15, 6, 5, 4, 9, 1, 13, 12, 3, 11]⟩,
   ⟨[804, 450, 67, 20], 11, #[1, 3, 6, 0, 4, 9, 14, 7, 15, 12, 8, 2, 10, 13, 11, 5]⟩,
   ⟨[292, 154, 98, 21], 9, #[0, 4, 7, 1, 13, 15, 9, 10, 12, 2, 8, 11, 6, 14, 3, 5]⟩,
   ⟨[547, 388, 194, 21], 9, #[1, 3, 7, 0, 2, 10, 11, 14, 8, 13, 12, 9, 5, 4, 15, 6]⟩,
   ⟨[1045, 292, 98, 26], 18, #[1, 7, 5, 2, 12, 15, 9, 0, 11, 10, 13, 8, 4, 3, 14, 6]⟩,
   ⟨[1172, 548, 98, 26], 1, #[0, 4, 8, 2, 14, 13, 9, 10, 1, 12, 15, 6, 5, 3, 11, 7]⟩,
   ⟨[1156, 549, 98, 26], 18, #[1, 4, 6, 2, 10, 13, 8, 11, 0, 12, 15, 9, 7, 14, 3, 5]⟩,
   ⟨[1044, 804, 98, 26], 1, #[0, 5, 7, 2, 12, 15, 6, 1, 10, 14, 13, 9, 4, 11, 3, 8]⟩,
   ⟨[1029, 523, 388, 82], 9, #[5, 1, 9, 10, 12, 0, 2, 11, 3, 13, 15, 8, 7, 14, 6, 4]⟩,
   ⟨[549, 322, 132, 83], 31, #[2, 4, 7, 0, 3, 11, 15, 9, 6, 12, 10, 14, 1, 5, 13, 8]⟩,
   ⟨[548, 322, 148, 83], 30, #[0, 3, 7, 1, 13, 8, 14, 9, 11, 12, 10, 15, 4, 2, 5, 6]⟩]
  valid := by decide +kernel

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate
