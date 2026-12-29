/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Catalogues
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.ConeInterface
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.CoreWeights
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.WeightsTwentyOne
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.WeightsTwentyA
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.WeightsTwentyB
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.WeightsTwentyC

/-!
# Catalogues for the neighborhood extensions

The matrices for 20 and 21 vertices are the same ones used in the weighted checks. Membership
in either catalogue therefore supplies weights and coefficients for the corresponding row budget.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine

/-- The 1 labeled representative on 13 vertices used for the extension checks. -/
def c13 : List (Array ℕ) :=
  [#[142, 4625, 4385, 1345, 418, 1556, 4744, 2129, 2076, 2146, 6184, 1920, 1094]]

/-- The 8 labeled representatives on 15 vertices used for the extension checks. -/
def c15 : List (Array ℕ) :=
  [#[1058, 2113, 8232, 1156, 832, 16389, 16402, 4616, 6160, 10384, 24585, 17154, 24960,
    5636, 7264],
   #[8198, 529, 289, 1216, 2306, 5124, 2568, 20488, 8724, 16706, 24616, 20560, 10400,
    5377, 3712],
   #[10242, 73, 8272, 386, 1540, 17024, 6150, 3112, 18952, 4400, 20624, 449, 9792, 4101,
    1312],
   #[16386, 321, 2072, 1060, 4164, 8328, 1554, 18720, 4738, 24896, 6216, 9348, 9488,
    6688, 641],
   #[16386, 4353, 2072, 1060, 4164, 8328, 1296, 2592, 8770, 20864, 6216, 9348, 9746,
    22816, 8705],
   #[16448, 524, 274, 8226, 5124, 2312, 11265, 27648, 8740, 5378, 720, 4320, 10768, 4552,
    129],
   #[16520, 8228, 4162, 1537, 18944, 1154, 2308, 4641, 25152, 408, 6184, 9296, 9348,
    6402, 273],
   #[16898, 2057, 20496, 1154, 772, 2240, 4384, 8232, 8272, 5137, 18952, 9250, 8772,
    6528, 1029]]

/-- The 15 labeled representatives on 20 vertices used for the extension checks. -/
def c20 : List (Array ℕ) :=
  [core20_0, core20_1, core20_2, core20_3, core20_4, core20_5, core20_6, core20_7,
    core20_8, core20_9, core20_10, core20_11, core20_12, core20_13, core20_14]

/-- The 4 labeled representatives on 21 vertices used for the extension checks. -/
def c21 : List (Array ℕ) :=
  [core21_0, core21_1, core21_2, core21_3]

/-- Each member of `c20` admits a weight list and two coefficients witnessing `Blocked` for 6
independent rows of sizes three through six totaling at most 30. They rule out such rows if
each independent six-set is missed by at most one row. -/
theorem blocked20 (r : Array ℕ) (h : r ∈ c20) : Blocked r 6 30 := by
  simp only [c20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact blocked20_0
  · exact blocked20_1
  · exact blocked20_2
  · exact blocked20_3
  · exact blocked20_4
  · exact blocked20_5
  · exact blocked20_6
  · exact blocked20_7
  · exact blocked20_8
  · exact blocked20_9
  · exact blocked20_10
  · exact blocked20_11
  · exact blocked20_12
  · exact blocked20_13
  · exact blocked20_14

/-- Each member of `c21` admits a weight list and two coefficients witnessing `Blocked` for 5
independent rows of sizes three through six totaling at most 24. They rule out such rows if
each independent six-set is missed by at most one row. -/
theorem blocked21 (r : Array ℕ) (h : r ∈ c21) : Blocked r 5 24 := by
  simp only [c21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact blocked21_0
  · exact blocked21_1
  · exact blocked21_2
  · exact blocked21_3

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
