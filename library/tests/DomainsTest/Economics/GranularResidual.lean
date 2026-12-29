/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.GranularResidual
import Mathlib.Probability.Distributions.Uniform

/-!
# Tests for the granular residual

The economy has two firms with sales $S = (2, 1)$ and $Y = 3$, so shares $s = (2/3, 1/3)$, no
common factor and $\gamma = 1$; the shocks are the signs of two fair coins, on the uniform
probability on `Bool × Bool`.

1. The two shocks are uncorrelated and have variance $1$, so the hypotheses of the page's theorem
   hold together.
2. The granular residual of this economy is $(g_1 - g_2)/6$.
3. The residual $g_1 - g_2$, six times the granular residual, attains the maximal correlation
   with TFP growth, and the residual $g_2 - g_1$ does not.
-/

open MeasureTheory ProbabilityTheory Domains.Economics.GranularResidual

namespace DomainsTest.Economics.GranularResidual

-- Two fair coins: the uniform probability on `Bool × Bool`.
private noncomputable abbrev μ : Measure (Bool × Bool) := Measure.uniformOfFinset Finset.univ

-- The uniform measure on the four outcomes is a probability measure.
private instance isProbabilityMeasure_μ : IsProbabilityMeasure μ := ⟨by
  simp [μ, Measure.uniformOfFinset]
  exact ENNReal.mul_inv_cancel (by norm_num) (by simp)⟩

-- Integrals against `μ` are averages over the four outcomes.
private theorem integral_μ (f : Bool × Bool → ℝ) : ∫ x, f x ∂μ = (4 : ℝ)⁻¹ * ∑ x, f x := by
  rw [integral_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Measure.real, μ, smul_eq_mul]
  exact .of_finite

-- The sign of a coin.
private def sign (b : Bool) : ℝ := if b then 1 else -1

-- The shocks of the two firms.
private def A : Fin 2 → Bool × Bool → ℝ := ![fun x => sign x.1, fun x => sign x.2]

-- 1. The shocks have variance `1`.
private theorem variance_A (i : Fin 2) : variance (A i) μ = 1 ^ 2 := by
  rw [variance_eq_sub MemLp.of_discrete]
  fin_cases i <;>
    simp only [A, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.pow_apply, integral_μ, Fintype.sum_prod_type, Fintype.sum_bool] <;>
    norm_num [sign]

-- 1. The shocks are uncorrelated.
private theorem covariance_A (i j : Fin 2) (h : i ≠ j) : covariance (A i) (A j) μ = 0 := by
  rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
  fin_cases i <;> fin_cases j <;>
    simp only [A, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.mul_apply, integral_μ, Fintype.sum_prod_type, Fintype.sum_bool,
      ne_eq, not_true_eq_false] at h ⊢ <;>
    norm_num [sign]

-- The economy: sales, shares, TFP growth, residuals and the granular residual.
private def S₀ : Fin 2 → ℝ := ![2, 1]

private noncomputable def s₀ : Fin 2 → ℝ := ![2 / 3, 1 / 3]

private noncomputable def tfp (ω : Bool × Bool) : ℝ := ∑ i, s₀ i * A i ω

private def res (w : Fin 2 → ℝ) (ω : Bool × Bool) : ℝ := ∑ i, w i * A i ω

private noncomputable def Γ₀ (ω : Bool × Bool) : ℝ :=
  (∑ i : Fin 2, S₀ i * (A i ω - (∑ j : Fin 2, A j ω) / ((2 : ℕ) : ℝ))) / ∑ i : Fin 2, S₀ i

-- 2. The granular residual of this economy is `(g₁ - g₂) / 6`.
example (ω : Bool × Bool) : Γ₀ ω = (A 0 ω - A 1 ω) / 6 := by
  simp only [Γ₀, S₀, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

-- 3. The residual `g₁ - g₂` attains the maximal correlation, and `g₂ - g₁` does not.
example : CDIS.correlation tfp (res ![1, -1]) μ = CDIS.correlation tfp Γ₀ μ ∧
    CDIS.correlation tfp (res ![-1, 1]) μ < CDIS.correlation tfp Γ₀ μ := by
  have h := granular_residual_maximizes_correlation_with_tfp μ (le_refl 2) S₀ 3 s₀
    (fun i => by fin_cases i <;> norm_num [S₀, s₀]) (fun i => by fin_cases i <;> norm_num [s₀])
    (fun _ j hj => absurd j.isLt (by omega)) ⟨0, 1, by norm_num [s₀]⟩ A
    (fun _ => MemLp.of_discrete) 1 (by norm_num) variance_A covariance_A 0 1 one_pos A
    (fun i ω => by simp)
  simp only [Fin.castLE_rfl, id_eq] at h
  obtain ⟨-, hmax⟩ := h
  have h₁ := hmax ![1, -1] (by simp [Fin.sum_univ_two]) fun h => by simpa using congrFun h 0
  have h₂ := hmax ![-1, 1] (by simp [Fin.sum_univ_two]) fun h => by simpa using congrFun h 0
  change CDIS.correlation tfp (res ![1, -1]) μ ≤ CDIS.correlation tfp Γ₀ μ ∧
    (CDIS.correlation tfp (res ![1, -1]) μ = CDIS.correlation tfp Γ₀ μ ↔
      ∃ c : ℝ, 0 < c ∧ res ![1, -1] = c • Γ₀) at h₁
  change CDIS.correlation tfp (res ![-1, 1]) μ ≤ CDIS.correlation tfp Γ₀ μ ∧
    (CDIS.correlation tfp (res ![-1, 1]) μ = CDIS.correlation tfp Γ₀ μ ↔
      ∃ c : ℝ, 0 < c ∧ res ![-1, 1] = c • Γ₀) at h₂
  refine ⟨h₁.2.mpr ⟨6, by norm_num, ?_⟩, lt_of_le_of_ne h₂.1 fun heq => ?_⟩
  · funext ω
    simp only [res, Γ₀, S₀, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    push_cast
    ring
  · obtain ⟨c, hc, hfun⟩ := h₂.2.mp heq
    have h := congrFun hfun (true, false)
    simp [res, Γ₀, S₀, A, sign, Fin.sum_univ_two] at h
    linarith

end DomainsTest.Economics.GranularResidual
