/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Profiles

/-!
Extension certificates for part 2 of 3 from the 11-vertex core.
-/

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate

open Finset

/-- Checked extensions starting with one of the listed rows of the 11-vertex core. -/
@[expose] public def partFrom11CB : Part preparedFrom11C 13 c16 where
  keys := [3, 10, 13, 20, 35, 43, 48, 49, 50, 72, 84, 85, 130, 138, 160, 204, 272, 274,
    290, 304, 320, 324, 386, 418, 448, 452, 516, 522, 525, 644, 652, 1027, 1028, 1042, 1045,
    1284, 1536, 1538, 1539]
  entries := [⟨[1298, 452, 69, 10], 21, #[0, 5, 9, 6, 3, 1, 12, 8, 15, 7, 14, 2, 10, 11, 13, 4]⟩,
   ⟨[1298, 196, 85, 10], 11, #[0, 5, 10, 4, 12, 1, 13, 8, 9, 7, 15, 2, 14, 3, 11, 6]⟩,
   ⟨[1284, 162, 51, 13], 34, #[3, 12, 1, 2, 4, 13, 0, 8, 9, 11, 15, 10, 14, 5, 6, 7]⟩,
   ⟨[652, 418, 35, 20], 21, #[0, 9, 5, 3, 6, 12, 1, 15, 8, 14, 7, 2, 10, 11, 13, 4]⟩,
   ⟨[652, 290, 43, 20], 11, #[0, 10, 5, 12, 4, 13, 1, 9, 8, 15, 7, 2, 14, 3, 11, 6]⟩,
   ⟨[1044, 418, 140, 35], 30, #[0, 8, 5, 2, 3, 12, 1, 15, 11, 10, 14, 9, 6, 13, 7, 4]⟩,
   ⟨[524, 418, 276, 35], 30, #[0, 8, 5, 3, 2, 12, 1, 11, 15, 14, 10, 9, 6, 13, 7, 4]⟩,
   ⟨[1045, 290, 132, 43], 32, #[2, 10, 7, 3, 5, 12, 0, 9, 6, 11, 15, 14, 1, 4, 13, 8]⟩,
   ⟨[1044, 290, 140, 43], 29, #[0, 10, 5, 12, 3, 13, 1, 11, 9, 8, 14, 15, 4, 2, 7, 6]⟩,
   ⟨[525, 388, 162, 49], 22, #[3, 1, 10, 6, 2, 12, 0, 14, 7, 15, 11, 8, 9, 4, 13, 5]⟩,
   ⟨[517, 452, 162, 49], 5, #[4, 0, 11, 1, 8, 14, 7, 15, 9, 13, 6, 5, 10, 12, 2, 3]⟩,
   ⟨[517, 388, 170, 49], 12, #[7, 0, 11, 8, 2, 12, 1, 13, 5, 15, 10, 9, 14, 4, 3, 6]⟩,
   ⟨[517, 452, 386, 49], 27, #[2, 1, 10, 0, 9, 3, 7, 14, 15, 13, 11, 6, 8, 12, 5, 4]⟩,
   ⟨[1029, 388, 105, 50], 9, #[6, 0, 11, 1, 8, 13, 10, 4, 9, 2, 14, 12, 15, 7, 5, 3]⟩,
   ⟨[1027, 386, 105, 84], 9, #[6, 11, 0, 1, 8, 10, 13, 4, 9, 2, 14, 12, 15, 7, 5, 3]⟩,
   ⟨[523, 258, 196, 85], 32, #[2, 7, 10, 5, 3, 0, 12, 6, 9, 15, 11, 14, 4, 1, 13, 8]⟩,
   ⟨[522, 274, 196, 85], 29, #[0, 5, 10, 3, 12, 1, 13, 9, 11, 14, 8, 15, 2, 4, 7, 6]⟩]
  valid := by decide +kernel

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate
