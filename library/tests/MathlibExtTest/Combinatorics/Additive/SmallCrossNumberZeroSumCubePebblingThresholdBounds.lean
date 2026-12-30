/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SmallCrossNumberZeroSumCubePebblingThresholdBounds

namespace MathlibExtTest.Combinatorics.Additive.SmallCrossNumberZeroSumCubePebblingThresholdBounds

open MetaMathlibExt

-- At ε = 1, every threshold lies between the constant one and the vertex count in Big-O order.
example (t : ℕ → ℝ) (ht : IsThresholdFunction
    (fun d s => solvableConfigurationProb (gridGraph d 2) (gridCost fun _ => 2) s) t) :
    (fun _ : ℕ => (1 : ℝ)) =O[Filter.atTop] t ∧
      t =O[Filter.atTop] fun d : ℕ => (2 : ℝ) ^ d := by
  simpa using cube_pebbling_threshold_bounds 1 zero_lt_one t ht

end MathlibExtTest.Combinatorics.Additive.SmallCrossNumberZeroSumCubePebblingThresholdBounds
