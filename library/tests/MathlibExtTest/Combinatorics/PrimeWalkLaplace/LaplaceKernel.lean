/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceKernel

/-!
# Alternating reciprocal sums
-/

open MathlibExt.Combinatorics.PrimeWalk Finset Filter Real

example : ∀ᶠ X : ℝ in atTop, ∀ b : ℕ,
    ‖∑ n ∈ Ico (cutoff X) b, (rho 1 n : ℂ) * (-1 : ℂ) ^ n‖ ≤ (X ^ 400)⁻¹ := by
  filter_upwards [long_kernel, eventually_ge_atTop (0 : ℝ)] with X h hx
  have ha : exp (-X) / 2 ≤ ‖(-1 : ℂ) - 1‖ := by
    rw [show (-1 : ℂ) - 1 = -(2 : ℂ) by norm_num, norm_neg, Complex.norm_ofNat]
    linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hx)]
  simpa using h (by simp : ‖(-1 : ℂ)‖ = 1) ha le_rfl 0 (by decide)
