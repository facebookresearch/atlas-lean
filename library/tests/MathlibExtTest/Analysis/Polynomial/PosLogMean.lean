/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.PosLogMean
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog

/-!
# Positive logarithmic mean checks

The mean equals the integral over `[0, 2π]` divided by `2π`, with `log⁺ s = log (max 1 s)`, and it
is `log 2` for `X - 4`. For a monic polynomial of positive degree with nonzero constant coefficient
it is positive, also when the polynomial has a zero on the unit circle. When the constant
coefficient is `0`, it is `0`.
-/

open Polynomial Real

namespace MathlibExtTest.Analysis.Polynomial.PosLogMean

private lemma posLogMean_eq_circleAverage (P : ℂ[X]) :
    P.posLogMean = circleAverage (fun z ↦ log⁺ (‖P.eval z‖ / √‖P.eval 0‖)) 0 1 := by
  have : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  rw [posLogMean, AddCircle.integral_haarAddCircle, circleAverage,
    ← AddCircle.intervalIntegral_preimage (2 * π) 0]
  simp [AddCircle.toCircle_apply_mk, circleMap]

-- The formula with the integral over `[0, 2π]`.
example (P : ℂ[X]) : P.posLogMean = 1 / (2 * π) * ∫ t in (0)..(2 * π),
    log (max 1 (‖P.eval (Complex.exp (t * Complex.I))‖ / √‖P.eval 0‖)) := by
  rw [posLogMean_eq_circleAverage, circleAverage, smul_eq_mul, one_div]
  simp [circleMap, posLog_eq_log_max_one (div_nonneg (norm_nonneg _) (sqrt_nonneg _))]

-- On the unit circle `|z - 4| ≥ 3 > √4`, and the mean of `log |z - 4|` is `log 4`.
example : (X - C 4 : ℂ[X]).posLogMean = log 2 := by
  have h4 : √‖(X - C 4 : ℂ[X]).eval 0‖ = 2 := by
    rw [show ‖(X - C 4 : ℂ[X]).eval 0‖ = 2 ^ 2 by simp; norm_num, sqrt_sq zero_le_two]
  have h : Set.EqOn (fun z : ℂ ↦ log⁺ (‖(X - C 4 : ℂ[X]).eval z‖ / 2))
      (fun z ↦ log ‖z - 4‖ - log 2) (Metric.sphere 0 |1|) := by
    intro z hz
    have hz : ‖z‖ = 1 := by simpa using hz
    have h3 : 3 ≤ ‖z - 4‖ := by
      have := norm_sub_norm_le (4 : ℂ) z
      rw [norm_sub_rev, hz] at this
      norm_num at this ⊢
      linarith
    simp only [eval_sub, eval_X, eval_C]
    rw [posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; linarith),
      log_div (by linarith) two_ne_zero]
  rw [posLogMean_eq_circleAverage, h4, circleAverage_congr_sphere h, circleAverage_fun_sub
    (circleIntegrable_log_norm_sub_const 1) (circleIntegrable_const _ _ _),
    circleAverage_log_norm_sub_const_eq_posLog, circleAverage_const,
    show ‖(4 : ℂ)‖ = 2 ^ 2 by norm_num, posLog_pow, posLog_eq_log (by norm_num)]
  push_cast
  ring

-- By Parseval's identity, `|P|` exceeds `√|P(0)|` somewhere on the unit circle.
private lemma posLogMean_pos {P : ℂ[X]} (hP : P.Monic) (hN : 0 < P.natDegree)
    (h0 : P.eval 0 ≠ 0) : 0 < P.posLogMean := by
  have : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  have hc : 0 < ‖P.eval 0‖ := norm_pos_iff.2 h0
  obtain ⟨z, hz, hlt⟩ : ∃ z : ℂ, ‖z‖ = 1 ∧ √‖P.eval 0‖ < ‖P.eval z‖ := by
    by_contra! H
    have hle : ∑ i ∈ P.support, ‖P.coeff i‖ ^ 2 ≤ ‖P.eval 0‖ := by
      rw [P.sum_sq_norm_coeff_eq_circleAverage]
      refine circleAverage_mono_on_of_le_circle
        (Continuous.continuousOn (by fun_prop)).circleIntegrable' fun z hz ↦ ?_
      rw [← sq_sqrt hc.le]
      gcongr
      exact H z (by simpa using hz)
    have hsub : {0, P.natDegree} ⊆ P.support := by
      simp [Finset.insert_subset_iff, coeff_zero_eq_eval_zero, h0, hP.ne_zero]
    have hge := Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun i _ _ ↦ sq_nonneg ‖P.coeff i‖
    rw [Finset.sum_pair hN.ne, coeff_natDegree, hP.leadingCoeff, coeff_zero_eq_eval_zero,
      norm_one] at hge
    nlinarith
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (x := ((Complex.arg z : ℝ) : AddCircle (2 * π))) ?_ (HasCompactSupport.of_compactSpace _)
    (fun _ ↦ posLog_nonneg) ?_
  · fun_prop
  · have ht : (AddCircle.toCircle (T := 2 * π) (Complex.arg z : ℝ) : ℂ) = z := by
      rw [AddCircle.toCircle_apply_mk, div_self two_pi_pos.ne', one_mul, Circle.coe_exp]
      simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
    rw [ht, Ne, posLog_eq_zero_iff, abs_of_nonneg (by positivity), not_le,
      one_lt_div (sqrt_pos.2 hc)]
    exact hlt

-- A zero on the unit circle is allowed.
example : 0 < (X - C 1 : ℂ[X]).posLogMean :=
  posLogMean_pos (monic_X_sub_C 1) (natDegree_X_sub_C (1 : ℂ) ▸ one_pos) (by simp)

-- By the convention `x / 0 = 0`, the mean is `0` when the constant coefficient is `0`.
example {P : ℂ[X]} (h0 : P.eval 0 = 0) : P.posLogMean = 0 := by
  simp [posLogMean, h0]

end MathlibExtTest.Analysis.Polynomial.PosLogMean
