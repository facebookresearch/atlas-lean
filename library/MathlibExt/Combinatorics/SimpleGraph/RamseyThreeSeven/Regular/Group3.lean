/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Checker

/-!
Disjointness checks for the 33-edge members of this block of the 16-vertex catalogue.
-/

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate

open Finset

/-- The checked matrices in block 7 of the 16-vertex core catalogue. -/
@[expose] public def regularBlock6 :
    {rs : List (Array Nat) // rs.all (fun r => arcs r != 66 || checkCore r) = true} := by
  refine ⟨[#[35328, 17664, 18504, 33924, 8896, 4544, 32820, 16440, 8738, 4369, 6154, 9221, 26144,
    39184, 36998, 24649],
    #[35840, 896, 25152, 22592, 17568, 33104, 1068, 40978, 24610, 6150, 4177, 8713, 42504, 6532,
      33052, 20641],
    #[35840, 896, 25152, 49248, 5440, 10760, 2076, 13314, 24594, 32806, 16529, 4193, 51344, 33188,
      5388, 12809],
    #[35840, 896, 33376, 16976, 9256, 18452, 2316, 25602, 36930, 4110, 4241, 8289, 26368, 39056,
      37032, 24837],
    #[38912, 13376, 34320, 18176, 18692, 12672, 33410, 17504, 32824, 2124, 142, 8721, 16419,
      51234, 12440, 8517]], ?_⟩
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil, and_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- The checked matrices in block 8 of the 16-vertex core catalogue. -/
@[expose] public def regularBlock7 :
    {rs : List (Array Nat) // rs.all (fun r => arcs r != 66 || checkCore r) = true} := by
  refine ⟨[#[43520, 21760, 45120, 28800, 17952, 35088, 18564, 33864, 8738, 4369, 2194, 1121, 526,
    269, 32858, 16549],
    #[47104, 18176, 28688, 41536, 35844, 19584, 20744, 33568, 8386, 2186, 4146, 561, 1093, 269,
      32870, 16537],
    #[47104, 18176, 42112, 35136, 37408, 25616, 21000, 18692, 4234, 8274, 2086, 1161, 337, 549,
      32994, 16413],
    #[47104, 18176, 42112, 35136, 37408, 25616, 21000, 18692, 8330, 2130, 4134, 649, 1105, 293,
      32994, 16413],
    #[47104, 18176, 42112, 37184, 35360, 21520, 25096, 18692, 8330, 4178, 2086, 1169, 553, 325,
      32994, 16413]], ?_⟩
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil, and_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- The checked matrices in block 9 of the 16-vertex core catalogue. -/
@[expose] public def regularBlock8 :
    {rs : List (Array Nat) // rs.all (fun r => arcs r != 66 || checkCore r) = true} := by
  refine ⟨[#[49154, 12289, 2568, 1284, 20640, 41040, 1696, 2384, 41096, 20548, 22600, 42116,
    34322, 18722, 9745, 6433],
    #[59392, 54272, 41280, 21120, 16800, 33360, 18468, 33816, 2580, 1320, 8834, 4417, 10250, 5125,
      91, 167],
    #[61440, 49728, 37024, 41232, 18952, 10500, 6274, 17476, 5160, 9234, 2944, 1136, 325, 553,
      147, 15],
    #[61440, 49920, 43016, 20612, 6336, 34368, 16688, 9240, 5186, 10274, 2464, 1556, 281, 645, 75,
      39]], ?_⟩
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil, and_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate
