/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GcdSumMoments.High.DyadicMoments

open MetaMathlibExt.DirichletPolynomial Real

-- At X = M² the sixth moment and fourth moment regimes meet.
example {M : ℕ} (hm : 1 ≤ M) {c : ℕ → ℂ} (hc : Controlled (2 * M) 0 (2 / M) c)
    (hw : ∀ t ∈ Set.Icc ((M : ℝ) ^ 2 / 2) ((M : ℝ) ^ 2),
      ‖value (2 * M) c t‖ ^ 2 * M ≤ 1) :
    (∫ t in (M : ℝ) ^ 2 / 2..(M : ℝ) ^ 2, (M : ℝ) ^ (24 / 7 : ℝ) *
      ‖value (2 * M) c t‖ ^ 16) ≤
        1280 * (M : ℝ) ^ 2 * (1 + log (16 * ((M : ℝ) ^ 2) ^ 4)) ^ 65 := by
  have h : 1 ≤ (M : ℝ) := by exact_mod_cast hm
  have h₄ : (M : ℝ) ^ 4 ≤ (M : ℝ) ^ 2 * (M : ℝ) ^ 7 := by
    rw [← pow_add]
    exact pow_le_pow_right₀ h (by decide)
  have he := integral_high_moment_le hm (p := 16) le_rfl (le_self_pow₀ h (by decide))
    (sq_nonneg _) le_rfl h (K := 1) le_rfl h₄ hc (fun t ht => by
      have hb := (le_mul_of_one_le_right (sq_nonneg _) h).trans (hw t ht)
      exact ⟨by nlinarith, hw t ht⟩)
  simpa only [one_pow, mul_one] using he
