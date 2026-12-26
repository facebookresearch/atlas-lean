/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Approximation.PositiveCoefficientLimits
import MathlibExt.Analysis.Approximation.UnboundedPolynomialLimits
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith

open Set Filter Polynomial
open scoped Topology

-- The second conjunct is Jiří Lebl, Basic Analysis II, v6.3, §11.7, Exercise 11.7.2, p. 189.
-- On [0,1] even nonnegative coefficients suffice for exp. On the whole real line not even
-- unrestricted complex coefficients suffice; reuse the existing proof of the exercise.
example : (∃ p : ℕ → ℝ[X], (∀ n k, 0 ≤ (p n).coeff k) ∧
    TendstoUniformlyOn (fun n x => (p n).eval x) Real.exp atTop (Icc 0 1)) ∧
    ¬ ∃ p : ℕ → ℂ[X], TendstoUniformly (fun n (x : ℝ) => (p n).eval (x : ℂ))
      (fun x : ℝ => (Real.exp x : ℂ)) atTop := by
  refine ⟨(uniform_limit_nonneg_coeff_iff _).mpr ?_,
    not_exists_tendstoUniformly_complex_polynomial_exp⟩
  refine ⟨fun k => (k.factorial : ℝ)⁻¹, fun _ => by positivity, ?_, fun x _ => ?_⟩
  · simpa using (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).summable
  · simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x).tsum_eq.symm

private noncomputable def spike (c x : ℝ) := if x = 1 then c else 0

-- Every nonnegative jump at 1 is possible for a pointwise limit; a negative jump is not.
example (c : ℝ) : (∃ p : ℕ → ℝ[X], (∀ n k, 0 ≤ (p n).coeff k) ∧
    ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n => (p n).eval x) atTop (𝓝 (spike c x))) ↔ 0 ≤ c := by
  rw [pointwise_limit_nonneg_coeff_iff]; constructor
  · rintro ⟨a, ha, -, hb, -⟩; simpa [spike] using (tsum_nonneg ha).trans hb
  · intro hc
    exact ⟨0, fun _ => le_rfl, summable_zero, by simpa [spike] using hc,
      fun x hx => by simp [spike, hx.2.ne]⟩

-- For uniform convergence the same spike must be zero. A positive coefficient would already
-- make the power series positive at 1/2, before it reached the endpoint.
example (c : ℝ) : (∃ p : ℕ → ℝ[X], (∀ n k, 0 ≤ (p n).coeff k) ∧
    TendstoUniformlyOn (fun n x => (p n).eval x) (spike c) atTop (Icc 0 1)) ↔ c = 0 := by
  rw [uniform_limit_nonneg_coeff_iff]; constructor
  · rintro ⟨a, ha, hs, he⟩
    have hz := he (1/2) (by constructor <;> norm_num)
    have hpos (k : ℕ) : 0 ≤ a k * (1/2 : ℝ) ^ k := mul_nonneg (ha k) (by positivity)
    have hsum := hs.of_nonneg_of_le hpos (fun k =>
      mul_le_of_le_one_right (ha k) (pow_le_one₀ (by norm_num) (by norm_num)))
    have hzero (k : ℕ) : a k = 0 := by
      have h := hsum.le_tsum k (fun j _ => hpos j)
      rw [← hz, spike, ite_eq_right (by norm_num)] at h
      exact (mul_eq_zero.mp (le_antisymm h (hpos k))).resolve_right (by positivity)
    simpa [spike, hzero] using he 1 (right_mem_Icc.mpr zero_le_one)
  · rintro rfl; exact ⟨0, fun _ => le_rfl, summable_zero, fun x _ => by simp [spike]⟩
