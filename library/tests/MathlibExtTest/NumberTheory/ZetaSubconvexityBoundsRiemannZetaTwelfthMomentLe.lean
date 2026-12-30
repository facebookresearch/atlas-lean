/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaSubconvexityBoundsRiemannZetaTwelfthMomentLe
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tests for `riemannZeta_twelfth_moment_le`

Verifies that `MetaMathlibExt.riemannZeta_twelfth_moment_le` has the expected signature, gives
a nonnegative constant (via `T = 1`), and yields explicit bounds for concrete exponents such as
`ε = 1`.
-/

namespace MathlibExtTest.NumberTheory.ZetaSubconvexityBoundsRiemannZetaTwelfthMomentLe

open Complex

-- Instantiation at `ε = 1` gives an upper bound by `C * T ^ 3` for all `T ≥ 1`.
example : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T →
    ∫ t in (1 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ 12 ≤ C * T ^ (3 : ℝ) := by
  obtain ⟨C, hC⟩ := MetaMathlibExt.riemannZeta_twelfth_moment_le (ε := 1) one_pos
  have h0 : 0 ≤ C := by
    have h1 := hC 1 le_rfl
    simp only [intervalIntegral.integral_same, Real.one_rpow, mul_one] at h1
    exact h1
  refine ⟨C, h0, fun T hT => ?_⟩
  simpa [show (2 : ℝ) + 1 = 3 by norm_num] using hC T hT

-- Every admissible constant at any `ε` is nonnegative (tested at `T = 1`).
example {ε : ℝ} (C : ℝ)
    (hC : ∀ T : ℝ, 1 ≤ T →
      ∫ t in (1 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ 12 ≤ C * T ^ (2 + ε)) : 0 ≤ C := by
  have h1 := hC 1 le_rfl
  simp only [intervalIntegral.integral_same, Real.one_rpow, mul_one] at h1
  exact h1

end MathlibExtTest.NumberTheory.ZetaSubconvexityBoundsRiemannZetaTwelfthMomentLe
