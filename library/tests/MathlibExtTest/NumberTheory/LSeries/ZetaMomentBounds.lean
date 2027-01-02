/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.ZetaMomentBounds

open Complex MetaMathlibExt

-- The removed pole is in the zero-free half-plane.
example (hRH : RiemannHypothesis) : riemannZeta₁ (2 * (1 / 2 : ℂ)) ≠ 0 :=
  riemannZeta₁_ne_zero_of_riemannHypothesis hRH (by norm_num)

-- For k = 2 the denominator has exponent 16 - 9 - 6 = 1.
example (hRH : RiemannHypothesis) :
    ∃ C K θ : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ (s : ℂ) (Y : ℝ), s.re = 3 / 8 → 4 ≤ |s.im| → 2 * |s.im| ≤ Y →
        (‖riemannZeta s‖ ^ 4 * ‖(riemannZeta (2 * s))⁻¹‖) ^ 2 ≤
          C * |s.im| * Real.exp (K * Real.log Y ^ θ) := by
  simpa only [show (1 / 2 : ℝ) - 1 / 8 = 3 / 8 by norm_num, pow_one] using
    exists_zeta_moment_left_bound hRH (δ := 1 / 8) (by norm_num) le_rfl 4 1 (by norm_num)
