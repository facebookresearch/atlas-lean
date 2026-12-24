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

/-- The checked matrices in block 4 of the 16-vertex core catalogue. -/
@[expose] public def regularBlock3 :
    {rs : List (Array Nat) // rs.all (fun r => arcs r != 66 || checkCore r) = true} := by
  refine ⟨[#[33312, 400, 20488, 8260, 35842, 26625, 35080, 25090, 5186, 3201, 25360, 4720, 43268,
    5288, 33956, 20561],
    #[33312, 16656, 4232, 8260, 35842, 19457, 18952, 34052, 10370, 5185, 8880, 4464, 27140, 38152,
      36962, 24721],
    #[33408, 16704, 4136, 8212, 17928, 35076, 3586, 3329, 8354, 4177, 37072, 24800, 26116, 39176,
      38930, 25633],
    #[33794, 18433, 41728, 34912, 33472, 17032, 16664, 8496, 4292, 1076, 12801, 12298, 52480,
      19588, 12386, 4125],
    #[34048, 8708, 16514, 21056, 7232, 8640, 32824, 36900, 6177, 3082, 16913, 49936, 8600, 53282,
      11276, 10433]], ?_⟩
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil, and_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- The checked matrices in block 5 of the 16-vertex core catalogue. -/
@[expose] public def regularBlock4 :
    {rs : List (Array Nat) // rs.all (fun r => arcs r != 66 || checkCore r) = true} := by
  refine ⟨[#[34048, 8708, 16514, 21056, 36960, 17168, 3096, 7172, 6177, 32810, 8385, 41408, 8600,
    23554, 41004, 18961],
    #[34048, 17024, 112, 8640, 11268, 12804, 49164, 36874, 18441, 3106, 4625, 37648, 19616, 49208,
      12610, 10433],
    #[34818, 1537, 49472, 24960, 17568, 8976, 10372, 32856, 4140, 20514, 12306, 20545, 36608,
      33896, 2588, 12421],
    #[34818, 17409, 18960, 34080, 32964, 16584, 8752, 4400, 8840, 4420, 12298, 12293, 36480,
      19776, 40998, 20505],
    #[34818, 17409, 27136, 38144, 12672, 12864, 18720, 34320, 600, 420, 8330, 4165, 18488, 33844,
      36934, 24713]], ?_⟩
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil, and_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- The checked matrices in block 6 of the 16-vertex core catalogue. -/
@[expose] public def regularBlock5 :
    {rs : List (Array Nat) // rs.all (fun r => arcs r != 66 || checkCore r) = true} := by
  refine ⟨[#[34824, 9220, 16898, 4353, 6304, 33104, 8864, 17488, 17448, 6212, 33154, 8721, 41496,
    22594, 41348, 21537],
    #[34824, 17412, 8706, 4353, 36960, 24720, 2448, 1632, 24648, 36996, 45186, 28737, 3608, 3364,
      35106, 17937],
    #[35328, 1408, 49248, 11328, 4448, 9236, 540, 14338, 49170, 24641, 4138, 16521, 50320, 33448,
      6916, 12549],
    #[35328, 1408, 49248, 11328, 4448, 10260, 156, 12354, 49170, 25601, 4618, 16425, 50320, 33448,
      6916, 12549],
    #[35328, 17664, 9792, 6528, 6240, 9360, 32916, 16488, 8714, 4357, 32806, 16409, 49688, 49444,
      14466, 13377]], ?_⟩
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil, and_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate
