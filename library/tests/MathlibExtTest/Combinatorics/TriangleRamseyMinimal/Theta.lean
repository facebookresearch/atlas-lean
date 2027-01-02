/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.TriangleRamseyMinimal.Theta

namespace MathlibExt.Combinatorics.TriangleRamseyMinimalThetaWanted

-- Unfold the conjecture at its public interface.
example : Asymptotics.IsTheta Filter.atTop
    (fun r : ℕ ↦ (sRamsey r : ℝ)) (fun r : ℕ ↦ (r : ℝ) ^ 2 * Real.log r) :=
  conjecture_holds

-- The two inequalities concern the same realized minimum degree.
example : ∀ᶠ r : ℕ in Filter.atTop, ∃ n G d, IsRamseyMinimal n G r ∧
    HasMinDegree n G d ∧ (r : ℝ) ^ 2 * Real.log r ≤ 4096 * (d : ℝ) ∧
    (d : ℝ) ≤ 4 * 10 ^ 18 * (r : ℝ) ^ 2 * Real.log r := by
  filter_upwards [eventual_lower, eventual_upper, Filter.eventually_gt_atTop 0]
    with r hl hu hr
  obtain ⟨n, G, hg, hd⟩ := sRamsey_spec hr
  exact ⟨n, G, _, hg, hd, hl, hu⟩

end MathlibExt.Combinatorics.TriangleRamseyMinimalThetaWanted
