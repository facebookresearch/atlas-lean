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

/-- The checked matrices in block 1 of the 16-vertex core catalogue. -/
@[expose] public def regularBlock0 :
    {rs : List (Array Nat) // rs.all (fun r => arcs r != 66 || checkCore r) = true} := by
  refine ⟨[#[672, 336, 40968, 20484, 51202, 13313, 12802, 49409, 3202, 3137, 49952, 13072, 34920,
    18532, 9368, 5268],
    #[1026, 49153, 41536, 12672, 33120, 8848, 16532, 2152, 2584, 4388, 14337, 50560, 50696, 17452,
      14402, 6166],
    #[1664, 2368, 51232, 35856, 16936, 9236, 57346, 24833, 36994, 36881, 4137, 8206, 26368, 6368,
      4308, 844],
    #[2208, 1104, 16904, 33028, 41474, 20737, 14338, 13313, 9256, 6164, 16770, 33345, 33504,
      16848, 42020, 22552],
    #[2688, 1344, 51216, 50208, 1572, 2328, 41090, 20545, 20514, 40977, 4122, 8229, 42368, 23104,
      8588, 4684]], ?_⟩
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil, and_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- The checked matrices in block 2 of the 16-vertex core catalogue. -/
@[expose] public def regularBlock1 :
    {rs : List (Array Nat) // rs.all (fun r => arcs r != 66 || checkCore r) = true} := by
  refine ⟨[#[3200, 832, 10264, 5156, 33316, 16664, 49282, 12353, 40994, 12306, 49161, 20485,
    35464, 17284, 11360, 5456],
    #[3200, 832, 10280, 5140, 33320, 16660, 49282, 12353, 36898, 24594, 24585, 36869, 18824,
      34436, 5728, 10576],
    #[7168, 37504, 18752, 9408, 33184, 16976, 32812, 16410, 4628, 2338, 49161, 8709, 8451, 55304,
      9380, 9298],
    #[7168, 45568, 49792, 35104, 18752, 16968, 32944, 12356, 1560, 294, 41217, 8217, 16515, 19586,
      12340, 1102],
    #[7168, 49920, 9984, 37024, 16832, 18504, 33328, 2584, 4118, 198, 49157, 8353, 8457, 55300,
      9266, 9290]], ?_⟩
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil, and_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- The checked matrices in block 3 of the 16-vertex core catalogue. -/
@[expose] public def regularBlock2 :
    {rs : List (Array Nat) // rs.all (fun r => arcs r != 66 || checkCore r) = true} := by
  refine ⟨[#[10752, 5376, 24768, 37056, 1632, 2448, 2076, 1068, 33314, 16657, 32914, 16481, 24586,
    36869, 39428, 25864],
    #[17152, 33920, 112, 9536, 37380, 11268, 18444, 12802, 36873, 2193, 16426, 37472, 18832,
      49320, 13377, 10514],
    #[18434, 33793, 41728, 35008, 10336, 33168, 16920, 8744, 17444, 4292, 12546, 4121, 52736,
      17556, 12609, 4142],
    #[18434, 33793, 43136, 13056, 35392, 18176, 8592, 4676, 32872, 184, 12322, 4117, 19592, 17484,
      45089, 16662],
    #[32770, 16385, 12832, 5392, 10376, 3140, 8608, 4688, 2632, 1412, 49704, 49456, 49292, 49236,
      15362, 15361]], ?_⟩
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil, and_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate
