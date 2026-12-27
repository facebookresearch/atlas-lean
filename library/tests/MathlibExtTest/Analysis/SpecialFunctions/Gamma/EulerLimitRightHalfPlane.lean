/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Gamma.EulerLimitRightHalfPlane

/-!
# Tests for Euler's limit for gamma in the right half-plane

At `s = 1` the gamma integral is `1`, so `(n + 1)! (n + 1) / (1 · 2 ⋯ (n + 2))` tends to `1`.
-/

open Filter Topology Nat

namespace MathlibExtTest.Analysis.SpecialFunctions.Gamma.EulerLimitRightHalfPlane

example : Tendsto (fun n : ℕ => ((n + 1)! : ℂ) * Complex.exp (1 * Real.log ((n : ℝ) + 1)) /
    ∏ j ∈ Finset.range (n + 2), ((1 : ℂ) + j)) atTop (𝓝 1) := by
  have h := Complex.tendsto_eulerLimit_integral_of_re_pos (s := 1) (by simp)
  have h1 := Complex.Gamma_eq_integral (s := 1) (by simp)
  rw [Complex.Gamma_one] at h1
  simp only [Complex.GammaIntegral] at h1
  rwa [← h1] at h

end MathlibExtTest.Analysis.SpecialFunctions.Gamma.EulerLimitRightHalfPlane
