/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.TriangleRamseyMinimal.Packing

namespace MathlibExt.Combinatorics.TriangleRamseyMinimalThetaWanted

-- The upper bound is attained or improved by an actual minimum degree.
example : ∀ᶠ r : ℕ in Filter.atTop, ∃ n G d, IsRamseyMinimal n G r ∧
    HasMinDegree n G d ∧ (d : ℝ) ≤ 4 * 10 ^ 18 * (r : ℝ) ^ 2 * Real.log r := by
  filter_upwards [eventual_upper, Filter.eventually_gt_atTop 0] with r hu hr
  obtain ⟨n, G, hg, hd⟩ := sRamsey_spec hr
  exact ⟨n, G, _, hg, hd, hu⟩

end MathlibExt.Combinatorics.TriangleRamseyMinimalThetaWanted
