/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.OesterleClosingEstimates

/-! Tests for `MathlibExt.NumberTheory.QuadraticForms.OesterleClosingEstimates`. -/

open Real

namespace OesterleClosingEstimatesTest

#check @MetaMathlibExt.exists_closingErrorTerms_le

/-- The estimates hold for every larger `λ`: from `d ≥ e^{λh}` with `λ ≥ λ₁`, for `h ≥ 1` and
`1 ≤ m ≤ √(h/2) + 1`, the first quantity `h/U` is at most `ε`. -/
example (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ lam₁ : ℝ, ∀ lam ≥ lam₁, ∀ (d m : ℝ) (h : ℕ), 1 ≤ h → 1 ≤ m →
      m ≤ √((h : ℝ) / 2) + 1 → exp (lam * h) ≤ d → |h / (√d / 2) ^ (1 / m)| ≤ ε := by
  obtain ⟨lam₁, H⟩ := MetaMathlibExt.exists_closingErrorTerms_le M hε
  refine ⟨max lam₁ 0, fun lam hlam d m h hh hm hmh hd => ?_⟩
  have hh1 : (0 : ℝ) ≤ h := by positivity
  have hd' : exp (lam₁ * h) ≤ d :=
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hlam) hh1)).trans hd
  have hcard : ((∅ : Finset ℕ).card : ℝ) ≤ logb 2 h + 1 := by
    have := logb_nonneg (b := 2) (x := h) (by norm_num) (by exact_mod_cast hh)
    simp only [Finset.card_empty, Nat.cast_zero]
    linarith
  exact (H d m h ∅ hh hm hmh (by simp) hcard hd').1

/-- With no primes, the product over `P` is `1` and the sum over `P` vanishes. -/
example (d : ℝ) :
    (log d)⁻¹ * ∏ p ∈ (∅ : Finset ℕ), ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹ = (log d)⁻¹ ∧
      (log d)⁻¹ * ∑ p ∈ (∅ : Finset ℕ), (p : ℝ) ^ (-(1 / 2) : ℝ) * log p / (1 - (p : ℝ)⁻¹) =
        0 := by
  simp

/-- The product term with a nonempty `P`: for `P = {2, 3}` (so `h ≥ 2`), the product term is at
most `ε` once `d ≥ e^{λ₁h}`. -/
example (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ lam₁ : ℝ, ∀ d : ℝ, exp (lam₁ * 2) ≤ d →
      |(log d)⁻¹ * ∏ p ∈ ({2, 3} : Finset ℕ), ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹| ≤ ε := by
  obtain ⟨lam₁, H⟩ := MetaMathlibExt.exists_closingErrorTerms_le M hε
  refine ⟨lam₁, fun d hd => ?_⟩
  have hcard : (({2, 3} : Finset ℕ).card : ℝ) ≤ logb 2 (2 : ℕ) + 1 := by
    norm_num [Real.logb_self_eq_one]
  have hP : ∀ p ∈ ({2, 3} : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
  exact (H d 1 2 {2, 3} (by norm_num) le_rfl (by
    have : (1 : ℝ) ≤ √((2 : ℕ) / 2 : ℝ) := by norm_num
    linarith) hP hcard (by exact_mod_cast hd)).2.2.2.2.1

end OesterleClosingEstimatesTest
