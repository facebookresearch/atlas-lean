/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.MaximumDomainOfAttraction
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import MathlibExt.Probability.Distributions.ExponentialMaximum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Pareto
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # A Pareto parent and its Fréchet maximum limit -/

open MeasureTheory ProbabilityTheory Filter Topology Real Set WantedExt.Probability

private noncomputable abbrev parent := cdf (paretoMeasure 1 1)

private lemma parent_apply (x : ℝ) : parent x = 1 - (max x 1)⁻¹ := by
  have hp : paretoPDFReal 1 1 = (Ici (1 : ℝ)).indicator (fun y : ℝ ↦ y ^ (-2 : ℝ)) := by
    funext y; by_cases hy : 1 ≤ y <;> simp [paretoPDFReal, indicator, hy]; norm_num
  rw [parent, cdf_paretoMeasure_eq_integral one_pos one_pos, hp,
    integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    Ici_inter_Iic]
  by_cases hx : 1 ≤ x
  · rw [max_eq_left hx, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx,
      integral_rpow (Or.inr ⟨by norm_num, by simp [uIcc_of_le hx]⟩)]
    norm_num [Real.rpow_neg_one]; ring
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge hx), max_eq_right (le_of_not_ge hx)]

private lemma parent_cdf : IsDistributionFunction parent := by
  have := isProbabilityMeasure_paretoMeasure (t := 1) (r := 1) one_pos one_pos
  exact ⟨tendsto_cdf_atBot _, tendsto_cdf_atTop _⟩

private noncomputable def target : StieltjesFunction ℝ :=
  ⟨expNegInvGlue, expNegInvGlue.monotone, fun _ ↦
    (expNegInvGlue.contDiff (n := 0)).continuous.continuousAt.continuousWithinAt⟩

private lemma target_cdf : IsDistributionFunction target := by
  constructor
  · apply tendsto_nhds_of_eventually_eq; exact (eventually_le_atBot (0 : ℝ)).mono
      (fun _ h ↦ expNegInvGlue.zero_of_nonpos h)
  · have h := continuous_exp.continuousAt.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
    apply (show Tendsto (fun x : ℝ ↦ exp (-x⁻¹)) atTop (𝓝 1) by
      simpa [Function.comp_def] using h).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change exp (-x⁻¹) = expNegInvGlue x
    simp [expNegInvGlue, hx.not_ge]

private lemma target_nd (c : ℝ) : target ≠ cdf (Measure.dirac c) := by
  intro eqn; have h := congrArg (fun F : StieltjesFunction ℝ ↦ F 1) eqn
  change expNegInvGlue 1 = cdf (Measure.dirac c) 1 at h
  rw [cdf_eq_real, Measure.dirac_real_apply] at h
  have e : expNegInvGlue 1 = exp (-1) := by norm_num [expNegInvGlue]
  rw [e] at h; by_cases hc : c ≤ 1
  · simp [indicator, hc] at h
  · simp [indicator, hc, (exp_pos (-1)).ne'] at h

-- At positive x the expected number of exceedances of nx is eventually exactly 1/x;
-- at nonpositive x it equals n, so this example also tests the zero-limit clause.
example : parent ∈ (maximumDomainOfAttraction target target_cdf target_nd).val := by
  apply (mem_maximumDomainOfAttraction_iff_exceedances _ _ _ _ parent_cdf).mpr
  refine ⟨fun n ↦ (n : ℝ), fun _ ↦ 0, fun n ↦ Nat.cast_pos.mpr n.pos, fun x _ ↦ ?_⟩
  have ht : Tendsto (fun n : ℕ+ ↦ (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  dsimp only; simp only [zero_add, parent_apply, show target x = expNegInvGlue x from rfl]
  by_cases hx : 0 < x
  · rw [ite_eq_right (expNegInvGlue.pos_of_pos hx).ne']
    rw [expNegInvGlue, ite_eq_right hx.not_ge, log_exp, neg_neg]
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [(ht.atTop_mul_const hx).eventually_ge_atTop 1] with n h
    rw [max_eq_left h]; field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast n.ne_zero]; ring
  · rw [ite_eq_left (expNegInvGlue.zero_of_nonpos (le_of_not_gt hx))]
    apply ht.congr; intro n
    have h : (n : ℝ) * x ≤ 1 := (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (le_of_not_gt hx)).trans zero_le_one
    change (n : ℝ) = (n : ℝ) * (1 - (1 - (max ((n : ℝ) * x) 1)⁻¹)); simp [max_eq_right h]

-- Direct check on four independent observations from the parent law: at x = 1, the CDF
-- of the maximum divided by four is (3/4)^4, not the parent CDF at that point (which is 0).
example : (Measure.pi (fun _ : Fin 4 ↦ parent.measure)).real
    {xs | (⨆ i : Fin 4, xs i) / 4 ≤ 1} = 81 / 256 := by
  have : IsProbabilityMeasure parent.measure :=
    parent.isProbabilityMeasure parent_cdf.1 parent_cdf.2
  have one : (parent.measure (Iic 4)).toReal = 3 / 4 := by
    rw [← measureReal_def, ← cdf_eq_real, cdf_measure_stieltjesFunction _ parent_cdf.1 parent_cdf.2]
    rw [parent_apply]; norm_num
  let μ := fun _ : Fin 4 ↦ parent.measure
  have hind := iIndepFun_pi (μ := μ) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have calcMax := hind.measureReal_iSup_le 4
  have hx (i : Fin 4) : (Measure.pi μ).real {xs | xs i ≤ 4} = 3 / 4 := by
    exact ((measurePreserving_eval μ i).hasLaw.measureReal_eq (p := (· ≤ 4))
      measurableSet_Iic).trans one
  simp only [div_le_iff₀ (by norm_num : (0 : ℝ) < 4), one_mul]
  change (Measure.pi μ).real {xs | (⨆ i : Fin 4, xs i) ≤ 4} = _
  simpa only [id_eq, hx, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    calcMax.trans (by norm_num [hx])

-- A two-point target need not be continuous. Even checking only its continuity points, no
-- choice of centering and positive scaling can turn deterministic observations into this law.
example (c : ℝ) (a b : ℕ+ → ℝ) (ha : ∀ n, 0 < a n) :
    let μ := bernoulliMeasure (0 : ℝ) 1 ⟨1 / 2, by constructor <;> norm_num⟩
    ∃ x, ContinuousAt (cdf μ) x ∧ ¬ Tendsto
      (fun n : ℕ+ ↦ cdf (Measure.dirac c) (b n + a n * x) ^ (n : ℕ)) atTop (𝓝 (cdf μ x)) := by
  intro μ
  have valid : IsDistributionFunction (cdf μ) := ⟨tendsto_cdf_atBot μ, tendsto_cdf_atTop μ⟩
  have nd (y : ℝ) : cdf μ ≠ cdf (Measure.dirac y) := by
    intro h; have eqn := congrArg (fun H : StieltjesFunction ℝ ↦ H (1 / 2)) h
    have hh : cdf μ (1 / 2) = 1 / 2 := by
      rw [cdf_eq_real]; exact bernoulliMeasure_real_apply_of_mem_of_notMem _ measurableSet_Iic
        (by norm_num) (by norm_num)
    change cdf μ (1 / 2) = cdf (Measure.dirac y) (1 / 2) at eqn
    rw [hh, cdf_eq_real, Measure.dirac_real_apply] at eqn
    by_cases hy : y ≤ 1 / 2 <;> norm_num [indicator, hy] at eqn
  by_contra! h
  apply dirac_notMem_maximumDomainOfAttraction _ valid nd c
  exact ((maximumDomainOfAttraction _ valid nd).property _).mpr
    ⟨⟨tendsto_cdf_atBot _, tendsto_cdf_atTop _⟩, a, b, ha, h⟩
