/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.ContaminationMixtureMR
import MathlibExt.Probability.Distributions.ChiSquareMedian
import MathlibExt.Probability.Distributions.GaussianErf
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Boundary checks for contamination mixture estimation -/

@[expose] public section

open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization
open ProbabilityTheory Real

private noncomputable def singletonFit : ContaminationMixture Unit :=
  ⟨fun _ => 0, fun _ => 1, fun _ => by norm_num, 1, by norm_num⟩

-- At the observed ratio the valid component wins. At a distant candidate it does not:
-- its standardized squared deviation is four, whereas the threshold is log 2.
example : singletonFit.selected 0 () = true ∧ singletonFit.selected 2 () = false := by
  constructor
  · apply (singletonFit.selected_eq_true_iff 0 ()).mpr
    norm_num [singletonFit]
    exact log_pos (by norm_num)
  · apply Bool.eq_false_iff.mpr
    intro h
    have hh := (singletonFit.selected_eq_true_iff 2 ()).mp h
    norm_num [singletonFit] at hh
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

-- The singleton ratio is a global maximizer, not just optimal among all-valid assignments.
example : (0 : ℝ) ∈ singletonFit.estimates := by
  intro t
  apply singletonFit.profileLikelihood_mono_of_residuals
  intro j
  simp [singletonFit, sq_nonneg]

-- Ratios 1 and 3 with standard errors 1 and 2 have all-valid IVW mean 7/5, not 2.
private noncomputable def pairFit : ContaminationMixture Bool :=
  ⟨fun j => if j then 3 else 1, fun j => if j then 2 else 1,
    fun j => by cases j <;> norm_num, 1, by norm_num⟩

example : pairFit.assignedIVW (fun _ => true) = 7 / 5 := by
  norm_num [ContaminationMixture.assignedIVW, ivw, ivwWeight, pairFit, Fintype.sum_bool]

-- With no variants the empty product is one at every candidate, hence every real is a fit.
example (D : ContaminationMixture (Fin 0)) : D.estimates = Set.univ := by
  ext θ
  simp [ContaminationMixture.estimates, ContaminationMixture.profileLikelihood]

-- A one-variant fit has no residual degree of freedom for estimating overdispersion.
example (m : ℝ) : singletonFit.adjustedConfidenceSet m = none := by
  let s := (Finset.univ : Finset Unit).filter fun j => singletonFit.selected m j = true
  have hc : s.card ≤ 1 := calc
    s.card ≤ (Finset.univ : Finset Unit).card := Finset.card_filter_le _ _
    _ = 1 := by simp
  have h : ¬ 2 ≤ s.card := by omega
  exact ite_eq_right h

-- At an actual MR switching point the two densities agree and the strict rule excludes it.
example : singletonFit.selected (sqrt (log 2)) () = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have ht := (singletonFit.selected_eq_true_iff (sqrt (log 2)) ()).mp h
  have hlog := (log_pos (by norm_num : (1 : ℝ) < 2)).le
  norm_num [singletonFit, Real.sq_sqrt hlog] at ht

private noncomputable def coincidentFit : ContaminationMixture Bool :=
  ⟨fun _ => 0, fun _ => 1, fun _ => by norm_num, 1, by norm_num⟩

-- Two selected, coincident ratios have one residual degree of freedom and no excess variation.
example : coincidentFit.adjustedConfidenceSet 0 = some (coincidentFit.confidenceSet 0 1) := by
  have hz : coincidentFit.selected 0 = fun _ => true := by
    funext j
    apply (coincidentFit.selected_eq_true_iff 0 j).mpr
    norm_num [coincidentFit]
    exact log_pos (by norm_num)
  rw [ContaminationMixture.adjustedConfidenceSet, hz]
  norm_num [ContaminationMixture.assignedIVW, ivw, ivwWeight, weightedSSR, coincidentFit,
    ContaminationMixture.confidenceSet]

-- An inflation factor less than one does not narrow the reference set.
example {ι : Type*} [Fintype ι] (D : ContaminationMixture ι) (m : ℝ) :
    D.confidenceSet m 0 = D.confidenceSet m 1 := by
  simp [ContaminationMixture.confidenceSet]

/-! The next check distinguishes the *sets*, not just the reported scale. We only need
`3.645 < χ²₁,₀.₉₅ ≤ 4.5`. Certify that coarse interval from the Gaussian integral, rather
than assuming a rounded table entry. -/

open MeasureTheory Set

private noncomputable def partialExp (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((-1 : ℝ) ^ k / k.factorial) * t ^ (2 * k)

private lemma exp_bounds (t : ℝ) : partialExp 7 t ≤ exp (-t ^ 2) ∧
    exp (-t ^ 2) ≤ partialExp 6 t := by
  by_cases ht : t = 0
  · subst t
    norm_num [partialExp, Finset.sum_range_succ, Nat.factorial]
  have hn : 0 ≠ -(t ^ 2) := (neg_lt_zero.mpr (sq_pos_of_ne_zero ht)).ne.symm
  have rem (n : ℕ) : ∃ c, exp (-t ^ 2) - partialExp n t =
      exp c * (-t ^ 2) ^ (n + 1) / (n + 1).factorial := by
    obtain ⟨c, _, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hn
      (f := exp) contDiff_exp.contDiffOn
    refine ⟨c, ?_⟩
    have coeff (k : ℕ) : iteratedDerivWithin k exp (uIcc 0 (-t ^ 2)) 0 = 1 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hn) contDiff_exp.contDiffAt
        left_mem_uIcc, iteratedDeriv_eq_iterate, iter_deriv_exp, exp_zero]
    rw [taylor_within_apply, iteratedDeriv_eq_iterate, iter_deriv_exp, sub_zero] at h
    convert h using 2
    unfold partialExp
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff, smul_eq_mul, mul_one, show -(t ^ 2) = -1 * t ^ 2 by ring, mul_pow, pow_mul]
    ring
  obtain ⟨u, hu⟩ := rem 7
  obtain ⟨v, hv⟩ := rem 6
  constructor
  · apply sub_nonneg.mp
    rw [hu, show (-t ^ 2) ^ (7 + 1) = t ^ 16 by ring]
    positivity
  · apply sub_nonpos.mp
    rw [hv, show (-t ^ 2) ^ (6 + 1) = -(t ^ 14) by ring]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (exp_nonneg _) (neg_nonpos.mpr (by positivity)))
      (by positivity)

private lemma integral_partialExp (n : ℕ) (x : ℝ) :
    (∫ t in (0 : ℝ)..x, partialExp n t) = ∑ k ∈ Finset.range (n + 1),
      ((-1 : ℝ) ^ k / k.factorial) * (x ^ (2 * k + 1) / (2 * k + 1 : ℕ)) := by
  unfold partialExp
  rw [intervalIntegral.integral_finsetSum
    (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  apply Finset.sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp

private lemma cutoff_bounds : 3.645 < chiSquareCriticalValue 1 (1/20) ∧
    chiSquareCriticalValue 1 (1/20) ≤ 4.5 := by
  have cdf_at (x : ℝ) (hx : 0 ≤ x) : cdf (chiSquareMeasure 1) (2 * x ^ 2) = erf x := by
    rw [cdf_chiSquareMeasure_one (by positivity), Real.sqrt_mul (by norm_num), sqrt_sq hx,
      ← erf_eq_two_mul_cdf_sub_one]
  have hs : 1.77 < √π ∧ √π < 1.78 := by
    constructor <;> nlinarith [Real.sq_sqrt pi_pos.le, sqrt_nonneg π, pi_gt_d2, pi_lt_d2]
  have hi : erf 1.35 < 0.95 := by
    have hb := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := (1.35 : ℝ)) (by norm_num)
      (f := fun t => exp (-t ^ 2)) (g := partialExp 6)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by unfold partialExp; fun_prop) _ _)
      (fun t _ => (exp_bounds t).2)
    rw [integral_partialExp] at hb
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    unfold erf
    rw [div_mul_eq_mul_div, div_lt_iff₀ (sqrt_pos.mpr pi_pos)]
    linarith [hs.1]
  have lo : 0.95 ≤ erf 1.5 := by
    have hb := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := (1.5 : ℝ)) (by norm_num)
      (f := partialExp 7) (g := fun t => exp (-t ^ 2))
      (Continuous.intervalIntegrable (by unfold partialExp; fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun t _ => (exp_bounds t).1)
    rw [integral_partialExp] at hb
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    unfold erf
    rw [div_mul_eq_mul_div, le_div_iff₀ (sqrt_pos.mpr pi_pos)]
    linarith [hs.2]
  let := isProbabilityMeasure_chiSquareMeasure (by decide : 0 < 1)
  have hα : 1 - (1 / 20 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  unfold chiSquareCriticalValue
  constructor
  · rw [← not_le, cdfQuantile_le_iff _ hα, not_le,
      show (3.645 : ℝ) = 2 * 1.35 ^ 2 by norm_num, cdf_at _ (by norm_num)]
    linarith
  · rw [cdfQuantile_le_iff _ hα, show (4.5 : ℝ) = 2 * 1.5 ^ 2 by norm_num, cdf_at _ (by norm_num)]
    linarith

private noncomputable def dispersedFit : ContaminationMixture Bool :=
  ⟨fun j => if j then 1 else -1, fun _ => 1, fun _ => by norm_num, 10, by norm_num⟩

private lemma log101_bounds : 4 < log 101 ∧ log 101 < 4.63 := by
  have h₁ := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 101 / 100)
  have h₂ := log_lt_log (by norm_num : (0 : ℝ) < 100) (by norm_num : (100 : ℝ) < 101)
  have h₃ : log 100 = 2 * (log 2 + log 5) := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, log_pow, log_ten_eq]
    norm_num
  rw [log_div (by norm_num) (by norm_num), h₃] at h₁
  rw [h₃] at h₂
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9, log_five_gt_d9, log_five_lt_d9]

-- At zero both ratios are selected and their IVW fit is zero. Their two squared residuals
-- sum to two on one residual degree of freedom. At ten neither ratio is selected.
private lemma dispersed_labels : dispersedFit.selected 0 = (fun _ => true) ∧
    dispersedFit.selected 10 = (fun _ => false) := by
  constructor
  · funext j
    apply (dispersedFit.selected_eq_true_iff 0 j).mpr
    cases j <;> norm_num [dispersedFit] <;> linarith [log101_bounds.1]
  · funext j
    apply Bool.eq_false_iff.mpr
    intro h
    have ht := (dispersedFit.selected_eq_true_iff 10 j).mp h
    cases j <;> norm_num [dispersedFit] at ht <;> linarith [log101_bounds.2]

private lemma dispersed_log_ratio :
    2 * (log (dispersedFit.profileLikelihood 0) - log (dispersedFit.profileLikelihood 10)) =
      2 * (log 101 + 1 / 101 - 1) := by
  have h (j : Bool) : 2 * (log (dispersedFit.validDensity 0 j) -
      log (dispersedFit.invalidDensity j)) = log 101 + 1 / 101 - 1 := by
    have e := two_mul_log_gaussianPDFReal_sub 0 0 (dispersedFit.ratio j)
      (by norm_num : 0 < (1 : NNReal)) (by norm_num : 0 < (101 : NNReal))
    cases j <;> norm_num [ContaminationMixture.validDensity, ContaminationMixture.invalidDensity,
      dispersedFit] at e ⊢ <;> linarith
  rw [← dispersedFit.likelihood_selected 0, ← dispersedFit.likelihood_selected 10,
    dispersed_labels.1, dispersed_labels.2]
  simp only [ContaminationMixture.likelihood, Fintype.prod_bool, ↓reduceIte, Bool.false_eq_true]
  have vpos (j : Bool) : 0 < dispersedFit.validDensity 0 j :=
    gaussianPDFReal_pos _ _ _ (by norm_num [dispersedFit])
  have fpos (j : Bool) : 0 < dispersedFit.invalidDensity j := gaussianPDFReal_pos _ _ _ (by
    norm_num [dispersedFit])
  rw [log_mul (vpos _).ne' (vpos _).ne', log_mul (fpos _).ne' (fpos _).ne']
  linarith [h true, h false]

-- With q = the exact 95% chi-square cutoff, the likelihood-ratio statistic at 10 lies
-- strictly between q and 2q. The residual adjustment changes membership, not just a number.
example : 10 ∉ dispersedFit.confidenceSet 0 1 ∧
    ∃ C, dispersedFit.adjustedConfidenceSet 0 = some C ∧ (10 : ℝ) ∈ C := by
  have hadj : dispersedFit.adjustedConfidenceSet 0 =
      some (dispersedFit.confidenceSet 0 (sqrt 2)) := by
    rw [ContaminationMixture.adjustedConfidenceSet, dispersed_labels.1]
    norm_num [ContaminationMixture.assignedIVW, ivw, ivwWeight, weightedSSR, Fintype.sum_bool,
      dispersedFit]
  constructor
  · change ¬ 2 * (_ - _) ≤ max 1 ((1 : ℝ) ^ 2) * _
    rw [dispersed_log_ratio]
    norm_num
    linarith [cutoff_bounds.2, log101_bounds.1]
  · refine ⟨_, hadj, ?_⟩
    change 2 * (_ - _) ≤ max 1 ((sqrt 2) ^ 2) * _
    rw [dispersed_log_ratio, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
    linarith [cutoff_bounds.1, log101_bounds.2]
