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
@[expose] public def partExclude17From11A : Part preparedExclude17From11 19 [] where
  keys := [21, 22, 25, 37, 38, 69, 81, 82, 84, 85, 138, 152, 153, 265, 324, 325, 385, 449,
    522, 546, 552, 554, 578, 582, 648, 650, 706, 772, 776, 800, 808, 832, 836, 960, 1033, 1041,
    1044, 1045, 1049, 1057, 1060, 1061, 1065]
  entries := []
  valid := by decide +kernel

/-- Checked extensions starting with one of the listed rows of the 11-vertex core. -/
@[expose] public def partExclude17From11B : Part preparedExclude17From11 19 [] where
  keys := [26, 41, 42, 70, 86, 137, 145, 146, 154, 193, 194, 208, 209, 210, 261, 289, 292,
    293, 296, 297, 321, 392, 393, 448, 518, 548, 550, 580, 642, 704, 804, 896, 904, 1029, 1030,
    1034, 1042, 1046, 1048, 1050, 1058, 1062, 1064, 1066]
  entries := []
  valid := by decide +kernel

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate
