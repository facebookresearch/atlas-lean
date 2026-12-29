/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Profiles

/-!
Extension certificates for the first-row partitions of this 12-vertex core.
-/

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate

open Finset

/-- Checked extensions starting with one of the listed rows of the 12-vertex core. -/
@[expose] public def partExclude17From12A : Part preparedExclude17From12 15 [] where
  keys := [13, 25, 37, 81, 100, 101, 152, 162, 224, 265, 266, 274, 280, 289, 292, 293, 294,
    529, 546, 577, 609, 642, 656, 672, 674, 704, 736, 769, 784, 785, 801, 802, 1036, 1037,
    1093, 1104, 1105, 1160, 2054, 2060, 2084, 2086, 2144, 2184, 2186, 2240, 2272, 3080, 3140,
    3200, 3264]
  entries := []
  valid := by decide +kernel

/-- Checked extensions starting with one of the listed rows of the 12-vertex core. -/
@[expose] public def partExclude17From12B : Part preparedExclude17From12 15 [] where
  keys := [14, 26, 38, 69, 97, 138, 146, 154, 208, 261, 262, 268, 269, 270, 273, 281, 282,
    290, 530, 545, 592, 593, 608, 658, 720, 770, 786, 800, 1029, 1033, 1041, 1048, 1049, 1089,
    1092, 1168, 1176, 1216, 1232, 2058, 2062, 2082, 2116, 2148, 2178, 2208, 2210, 3076, 3084,
    3136, 3208]
  entries := []
  valid := by decide +kernel

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate
