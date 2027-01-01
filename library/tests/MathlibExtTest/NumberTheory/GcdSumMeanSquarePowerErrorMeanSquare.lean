/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GcdSumMeanSquarePowerErrorMeanSquare

open MetaMathlibExt Polynomial

-- At k = 2 the exact lower endpoint for η is 1 + 1/4 + 1/8.
example (hRH : RiemannHypothesis) :
    ∃ P : ℝ[X], ∀ η : ℝ, 11 / 8 ≤ η → ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      (∫ u in (1 : ℝ)..T,
        ((∑ n ∈ Finset.Icc 1 ⌊u⌋₊, gcdSumMean n ^ 2) - u * P.eval (Real.log u)) ^ 2) ≤
          C * T ^ (7 / 4 : ℝ) * Real.exp (2 * η * Real.log T / Real.log (Real.log T)) := by
  obtain ⟨P, h⟩ := gcdSumMean_pow_error_sq_integral_le hRH 2 le_rfl
  refine ⟨P, fun η hη => ?_⟩
  rw [show (7 / 4 : ℝ) = 2 - 1 / (2 : ℝ) ^ 2 by norm_num]
  apply h η
  norm_num [Nat.choose] at hη ⊢
  exact hη
