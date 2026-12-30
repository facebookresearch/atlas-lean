/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EwensPitmanBlockCountsFluctuationsIteratedLog
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Tests for the fluctuations of the block counts of the Ewens–Pitman urn

The instances use `α = 1 / 2` with `θ = 0`, `θ = 1` or the negative value `θ = -1 / 4`. -/

namespace MathlibExtTest.Probability.EwensPitmanBlockCountsFluctuationsIteratedLog

open ProbabilityTheory.EwensPitman WantedExt.Probability.EwensPitmanWanted
open MeasureTheory ProbabilityTheory Filter Topology

-- For `α = 1 / 2` and `θ = 0` the mean of the diversity is `2 / √π`.
example : ∫ x, diversity (1 / 2) x
    ∂law (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) = 2 / √Real.pi := by
  have h := (blockCounts_fluctuations_iteratedLog (α := 1 / 2) (θ := 0) (by norm_num)
    (by norm_num) (by norm_num)).2.1 1
  have h1 : Real.Gamma (0 + ((1 : ℕ) : ℝ) * (1 / 2) + 1) = 1 / 2 * √Real.pi := by
    rw [show (0 : ℝ) + ((1 : ℕ) : ℝ) * (1 / 2) + 1 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have h2 : Real.Gamma (0 / (1 / 2) + ((1 : ℕ) : ℝ) + 1) = 1 := by
    rw [show (0 : ℝ) / (1 / 2) + ((1 : ℕ) : ℝ) + 1 = 2 by norm_num, Real.Gamma_two]
  have h3 : (0 : ℝ) / (1 / 2) + 1 = 1 := by norm_num
  have hπ := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [h1, h2, h3, zero_add, Real.Gamma_one] at h
  simp only [pow_one] at h
  rw [h]
  field_simp

-- For `α = 1 / 2` and `θ = 0` the second moment of the diversity is `2`.
example : ∫ x, diversity (1 / 2) x ^ 2
    ∂law (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) = 2 := by
  have h := (blockCounts_fluctuations_iteratedLog (α := 1 / 2) (θ := 0) (by norm_num)
    (by norm_num) (by norm_num)).2.1 2
  have h1 : Real.Gamma (0 + ((2 : ℕ) : ℝ) * (1 / 2) + 1) = 1 := by
    rw [show (0 : ℝ) + ((2 : ℕ) : ℝ) * (1 / 2) + 1 = 2 by norm_num, Real.Gamma_two]
  have h2 : Real.Gamma (0 / (1 / 2) + ((2 : ℕ) : ℝ) + 1) = 2 := by
    rw [show (0 : ℝ) / (1 / 2) + ((2 : ℕ) : ℝ) + 1 = 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_two, mul_one]
  have h3 : (0 : ℝ) / (1 / 2) + 1 = 1 := by norm_num
  rw [h1, h2, h3, zero_add, Real.Gamma_one] at h
  rw [h]
  norm_num

-- The proportion of blocks of size one tends to `α` almost surely.
example {α θ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) :
    ∀ᵐ x ∂law α θ hα₀.le hα₁ hθ,
      Tendsto (fun n : ℕ ↦ ((x n).parts.count 1 : ℝ) / (x n).parts.card) atTop (𝓝 α) := by
  obtain ⟨h1, -, -, -, h2⟩ := blockCounts_fluctuations_iteratedLog hα₀ hα₁ hθ
  filter_upwards [h1, (h2 1 one_pos).1] with x ⟨hS, hK⟩ hx
  have h3 := hx.div hK hS.ne'
  have h4 : blockFreq α 1 * diversity α x / diversity α x = α := by
    rw [mul_div_cancel_right₀ _ hS.ne']
    simp [blockFreq]
  rw [h4] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) ^ α := Real.rpow_pos_of_pos (by exact_mod_cast hn) α
  exact div_div_div_cancel_right₀ hn0.ne' _ _

-- For `α = 1 / 2` and `θ = 1`, the count `K_n` is almost surely above and below `√n S`
-- infinitely often.
example : ∀ᵐ x ∂law (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num),
    (∃ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 / 2 : ℝ) * diversity (1 / 2) x < (x n).parts.card) ∧
      ∃ᶠ n : ℕ in atTop, ((x n).parts.card : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) * diversity (1 / 2) x := by
  filter_upwards [(blockCounts_fluctuations_iteratedLog (α := 1 / 2) (θ := 1) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2.1] with x ⟨h1, h2⟩
  have h3 := zero_lt_one.trans_eq h1.symm
  have h4 := h2.trans_lt (EReal.neg_lt_zero.2 zero_lt_one)
  constructor
  · refine (frequently_lt_of_lt_limsup (by isBoundedDefault) h3).mono fun n hn ↦ ?_
    by_contra h
    refine absurd (EReal.coe_pos.1 hn) (not_lt.2 ?_)
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (not_lt.1 h)) (Real.sqrt_nonneg _)
  · refine (frequently_lt_of_liminf_lt (by isBoundedDefault) h4).mono fun n hn ↦ ?_
    by_contra h
    refine absurd (EReal.coe_neg'.1 hn) (not_lt.2 ?_)
    exact div_nonneg (sub_nonneg.2 (not_lt.1 h)) (Real.sqrt_nonneg _)

-- For `α = 1 / 2`, `r = 2` and the negative value `θ = -1 / 4`, the constant `p_α(2)` is `1 / 8`.
example : ∀ᵐ x ∂law (1 / 2) (-1 / 4) (by norm_num) (by norm_num) (by norm_num),
    limsup (fun n : ℕ ↦ (((((x n).parts.count 2 : ℝ) - centering (1 / 2) (-1 / 4) 2 x n) /
      √(2 * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (Real.log n)) : ℝ) : EReal)) atTop =
        ((√(1 / 8 * diversity (1 / 2) x) : ℝ) : EReal) := by
  have hb : blockFreq (1 / 2) 2 = 1 / 8 := by
    simp only [blockFreq, Nat.add_one_sub_one, ascPochhammer_one, Polynomial.eval_X]
    norm_num [Nat.factorial]
  filter_upwards [((blockCounts_fluctuations_iteratedLog (α := 1 / 2) (θ := -1 / 4) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2.2 2 two_pos).2.2] with x hx
  rw [← hb]
  exact hx.1

-- The absolute normalized fluctuations of `K_n` and of the number of blocks of size `3` converge
-- in distribution to the absolute value of a standard Gaussian variable.
example : TendstoInDistribution
      (fun (n : ℕ) (x : (m : ℕ) → m.Partition) ↦ |(((x n).parts.card : ℝ) -
        (n : ℝ) ^ (1 / 2 : ℝ) * diversity (1 / 2) x) / √((x n).parts.card : ℝ)|)
      atTop (fun y : ℝ ↦ |y|) (fun _ ↦ law (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num))
      (gaussianReal 0 1) ∧
    TendstoInDistribution
      (fun (n : ℕ) (x : (m : ℕ) → m.Partition) ↦ |(((x n).parts.count 3 : ℝ) -
        centering (1 / 2) 1 3 x n) / √((x n).parts.count 3 : ℝ)|)
      atTop (fun y : ℝ ↦ |y|) (fun _ ↦ law (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num))
      (gaussianReal 0 1) := by
  obtain ⟨-, -, h1, -, h2⟩ := blockCounts_fluctuations_iteratedLog (α := 1 / 2) (θ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h1.continuous_comp continuous_abs, (h2 3 (by norm_num)).2.1.continuous_comp continuous_abs⟩

end MathlibExtTest.Probability.EwensPitmanBlockCountsFluctuationsIteratedLog
