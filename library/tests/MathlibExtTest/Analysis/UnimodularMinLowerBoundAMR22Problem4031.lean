/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Analysis.Complex.Basic
import MathlibExt.Analysis.UnimodularMinLowerBoundAMR22Problem4031

/-! # Tests for unimodular polynomials with large minimum on the circle -/

namespace MathlibExtTest.Analysis.UnimodularMinLowerBoundAMR22Problem4031

open MathlibExt.Analysis.UltraflatUnimodularPolynomialsAMR22Problem4031Wanted

/-- At `ε = 1` the bound says that the polynomial has no zero on the unit circle, for large `n`. -/
example : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n → ∃ a : Fin (n + 1) → ℂ, (∀ k, ‖a k‖ = 1) ∧
    ∀ z : ℂ, ‖z‖ = 1 → polyEval a z ≠ 0 := by
  obtain ⟨n₀, h⟩ := unimodularMinLowerBound_holds 1 one_pos
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨a, ha, hz⟩ := h n hn
  exact ⟨a, ha, fun z hz' => norm_pos_iff.1 (by simpa using hz z hz')⟩

/-- The minimum of `‖polyEval a z‖` over the unit circle exceeds `c` exactly when every value there
does, so `unimodularMinLowerBound` bounds that minimum. -/
example {n : ℕ} (a : Fin (n + 1) → ℂ) (c : ℝ) :
    c < sInf ((fun z => ‖polyEval a z‖) '' Metric.sphere 0 1) ↔
      ∀ z : ℂ, ‖z‖ = 1 → c < ‖polyEval a z‖ := by
  have hc : Continuous fun z => ‖polyEval a z‖ := by
    unfold polyEval
    fun_prop
  simpa using (isCompact_sphere 0 1).lt_sInf_iff_of_continuous ⟨1, by simp⟩ hc.continuousOn c

end MathlibExtTest.Analysis.UnimodularMinLowerBoundAMR22Problem4031
