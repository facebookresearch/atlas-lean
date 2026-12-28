/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.SpatialSIRSpreading

namespace DomainsTest.Biology.Epidemiology.SpatialSIRSpreading

open WantedExt.Biology.SpatialSIRSpreadingWanted Real

/-- For unit diffusivity and removal and transmission rates, initial susceptible density two
gives speed two. The disks with speeds one and three satisfy the two uniform estimates. -/
example {I₀ : Plane → ℝ} {S I : ℝ → Plane → ℝ}
    (hcont : Continuous I₀) (hpos : ∀ x, 0 ≤ I₀ x) (hk : HasCompactSupport I₀) (hne : I₀ ≠ 0)
    (hsol : IsSpatialSolution 1 1 1 S I) (hs : ∀ x, S 0 x = 2) (hi : ∀ x, I 0 x = I₀ x) :
    ∃ w : Plane → ℝ, (∀ x, 0 < w x) ∧ ∀ δ : ℝ, 0 < δ →
      ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t →
        (∀ x, ‖x‖ ≤ t → |cumulativeInfection I t x - w x| < δ) ∧
        (∀ x, 3 * t ≤ ‖x‖ → |cumulativeInfection I t x| < δ) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, w, _, _, _, hw, _, _, hspread, _⟩ :=
    spreading_speed 1 1 1 2 I₀ S I one_pos one_pos one_pos (by norm_num)
      hcont hpos hk hne hsol hs hi (by norm_num)
  refine ⟨w, hw.2.1, fun δ hδ => ?_⟩
  norm_num at hspread
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num, one_mul, show (2 : ℝ) + 1 = 3 by norm_num]
    using hspread 1 one_pos (by norm_num) δ hδ

end DomainsTest.Biology.Epidemiology.SpatialSIRSpreading
