/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HamiltonianMonteCarlo.ConcaveDistanceTransform

/-! # Concave distance transform for HMC contraction: examples

The transform vanishes at zero, is nonnegative on $[0, \infty)$, and reduces to the identity when
$a = 0$. -/

namespace MathlibExtTest.Probability.HamiltonianMonteCarlo.ConcaveDistanceTransform

open MathlibExt.Probability.HamiltonianMonteCarlo

example (a R₁ : ℝ) : concaveDistanceTransform a R₁ 0 = 0 := by
  simp [concaveDistanceTransform]

example (a R₁ : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ concaveDistanceTransform a R₁ r :=
  intervalIntegral.integral_nonneg hr fun _ _ ↦ (Real.exp_pos _).le

example (R₁ r : ℝ) : concaveDistanceTransform 0 R₁ r = r := by
  simp [concaveDistanceTransform]

end MathlibExtTest.Probability.HamiltonianMonteCarlo.ConcaveDistanceTransform
