/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.UltraflatPolynomials.Rounding
import MathlibExt.Analysis.UltraflatUnimodularPolynomialsAMR22Problem4031

/-! # Tests for ultraflat unimodular polynomials -/

namespace MathlibExtTest.Analysis.UltraflatUnimodularPolynomialsAMR22Problem4031

open MathlibExt.Analysis.UltraflatPolynomials
open MathlibExt.Analysis.UltraflatUnimodularPolynomialsAMR22Problem4031Wanted

/-- The value of `1 + 2 z + 3 z ^ 2` at `2`. -/
example : polyEval (n := 2) ![1, 2, 3] 2 = 17 := by
  simp [polyEval, Fin.sum_univ_succ]
  norm_num

/-- Coefficients of modulus one do not suffice: `1 + z` vanishes at `-1`. -/
example : polyEval (n := 1) ![1, 1] (-1) = 0 := by
  simp [polyEval]

/-- The theorem at `ε = 1 / 10`. -/
example : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n → ∃ a : Fin (n + 1) → ℂ, (∀ k, ‖a k‖ = 1) ∧
    ∀ z : ℂ, ‖z‖ = 1 → 9 / 10 * √n < ‖polyEval a z‖ ∧ ‖polyEval a z‖ < 11 / 10 * √n := by
  obtain ⟨n₀, h⟩ := unimodularUltraflat_holds (1 / 10) (by norm_num)
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨a, ha, hz⟩ := h n hn
  norm_num at hz
  exact ⟨a, ha, hz⟩

/-- Rounding the zero polynomial gives unimodular coefficients whose polynomial is at most of the
order `√(n * log n)` on the unit circle. -/
example (n : ℕ) : ∃ a : Fin (n + 1) → ℂ, (∀ k, ‖a k‖ = 1) ∧ ∀ z : ℂ, ‖z‖ = 1 →
    ‖polyEval a z‖ ≤ 2 * √(2 * Real.log (4 * ((n : ℝ) + 1) ^ 2)) * √((n : ℝ) + 1) + 7 := by
  simpa [polyEval] using
    exists_unimodular_rounding (n := n) (V := (n : ℝ) + 1) 0 (by simp) (by simp)

end MathlibExtTest.Analysis.UltraflatUnimodularPolynomialsAMR22Problem4031
