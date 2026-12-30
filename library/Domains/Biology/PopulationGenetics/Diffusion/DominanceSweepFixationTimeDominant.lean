/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Moments.Variance
public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepMeanExplosionTimeEq
public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepFixation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Length of a dominant sweep

The theorem `fixationTime_dominant` gives the logarithmic correction to the mean fixation
time and the positive limit of the variance multiplied by the selection coefficient.
Smooth potentials identify both moments with Green integrals. Reflection and rescaling
reduce their asymptotics to estimates for Dawson's integral.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Theorem 3, item 2, equation (4.3) (not read; unverified).
-/

@[expose] public section

open MeasureTheory Filter Set Real Asymptotics ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted

open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
open MathlibExt.Biology.PopulationGenetics.Diffusion (diffusionGenerator fixationProb)

section Helpers

/-- The primitive of the reflected scale density, with the constant factor removed. -/
private noncomputable def reflectedScale (z : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..z, exp (u ^ 2)

/-- Dawson's integral, the primitive divided by the reflected scale density. -/
private noncomputable def dawson (z : ℝ) : ℝ :=
  reflectedScale z / exp (z ^ 2)

private theorem continuous_exp_sq : Continuous (fun z : ℝ => exp (z ^ 2)) := by
  fun_prop

private theorem hasDerivAt_reflectedScale (z : ℝ) :
    HasDerivAt reflectedScale (exp (z ^ 2)) z :=
  (continuous_exp_sq.integral_hasStrictDerivAt 0 z).hasDerivAt

private theorem reflectedScale_zero : reflectedScale 0 = 0 :=
  intervalIntegral.integral_same

private theorem strictMono_reflectedScale : StrictMono reflectedScale :=
  strictMono_of_deriv_pos fun z => by
    rw [(hasDerivAt_reflectedScale z).deriv]
    exact exp_pos _

private theorem reflectedScale_pos {z : ℝ} (hz : 0 < z) : 0 < reflectedScale z := by
  rw [← reflectedScale_zero]
  exact strictMono_reflectedScale hz

private theorem sweepScaleDensity_dominant (a x : ℝ) :
    sweepScaleDensity (a ^ 2) 1 x = exp ((a * (1 - x)) ^ 2) / exp (a ^ 2) := by
  rw [sweepScaleDensity, ← exp_sub]
  congr 1
  ring

private theorem sweepScale_dominant {a : ℝ} (ha : 0 < a) (x : ℝ) :
    sweepScale (a ^ 2) 1 x =
      (reflectedScale a - reflectedScale (a * (1 - x))) / (a * exp (a ^ 2)) := by
  unfold sweepScale
  simp_rw [sweepScaleDensity_dominant, intervalIntegral.integral_div]
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := x)
    (fun y : ℝ => exp ((a * y) ^ 2)) 1
  rw [sub_zero] at h
  rw [h]
  rw [intervalIntegral.integral_comp_mul_left (f := fun y : ℝ => exp (y ^ 2)) ha.ne',
    smul_eq_mul, mul_one, ← intervalIntegral.integral_interval_sub_left
      (continuous_exp_sq.intervalIntegrable 0 a)
      (continuous_exp_sq.intervalIntegrable 0 (a * (1 - x)))]
  simp only [reflectedScale]
  ring

private theorem sweepScale_one_dominant {a : ℝ} (ha : 0 < a) :
    sweepScale (a ^ 2) 1 1 = reflectedScale a / (a * exp (a ^ 2)) := by
  rw [sweepScale_dominant ha, sub_self, mul_zero, reflectedScale_zero, sub_zero]

private theorem sweepGreen_dominant_zero {a z : ℝ} (hz : z ∈ Ioo 0 a) :
    sweepGreen (a ^ 2) 1 0 (1 - z / a) =
      2 * dawson z / (z * (1 - z / a)) * (1 - reflectedScale z / reflectedScale a) := by
  have ha : 0 < a := hz.1.trans hz.2
  have hx : 0 < 1 - z / a := sub_pos.mpr ((div_lt_one ha).mpr hz.2)
  have he : a * (1 - (1 - z / a)) = z := by field_simp; ring
  rw [sweepGreen, ite_eq_left hx.le, sweepScale_one_dominant ha, sweepScale_dominant ha,
    sweepScaleDensity_dominant, he, dawson]
  have hf := (reflectedScale_pos ha).ne'
  have hz0 := hz.1.ne'
  have hez := (exp_pos (z ^ 2)).ne'
  have hea := (exp_pos (a ^ 2)).ne'
  have hdiff : 0 < a - z := sub_pos.mpr hz.2
  have hprod : z * a - z ^ 2 ≠ 0 := by
    rw [show z * a - z ^ 2 = z * (a - z) by ring]
    exact (mul_pos hz.1 hdiff).ne'
  field_simp [hprod]
  field_simp [hz0]
  ring

private theorem sweepGreen_dominant_of_lt {a u z : ℝ} (hu : 0 < u) (huz : u < z)
    (hz : z < a) :
    sweepGreen (a ^ 2) 1 (1 - u / a) (1 - z / a) =
      sweepGreen (a ^ 2) 1 0 (1 - z / a) *
        (reflectedScale u / reflectedScale z *
          ((reflectedScale a - reflectedScale z) / (reflectedScale a - reflectedScale u))) := by
  have hz0 : 0 < z := hu.trans huz
  have ha : 0 < a := hz0.trans hz
  have hza : 0 < z / a := div_pos hz0 ha
  have hξ : 0 < 1 - z / a := sub_pos.mpr ((div_lt_one ha).mpr hz)
  have hxξ : ¬1 - u / a ≤ 1 - z / a := by
    have := (div_lt_div_iff_of_pos_right ha).mpr huz
    linarith
  have hfz : 0 < reflectedScale z := reflectedScale_pos hz0
  have hfa : 0 < reflectedScale a := reflectedScale_pos ha
  have hfu : 0 < reflectedScale a - reflectedScale u :=
    sub_pos.mpr (strictMono_reflectedScale (huz.trans hz))
  have hdz : 0 < exp ((a * (1 - (1 - z / a))) ^ 2) :=
    exp_pos _
  have hda : 0 < exp (a ^ 2) := exp_pos _
  have he (v : ℝ) : a * (1 - (1 - v / a)) = v := by field_simp; ring
  rw [sweepGreen, ite_eq_right hxξ, sweepGreen, ite_eq_left hξ.le, sweepScale_one_dominant ha]
  simp only [sweepScale_dominant ha, sweepScaleDensity_dominant, he] at *
  field_simp
  ring

/-- A change of variables that puts the mass of the integral near the origin. -/
private theorem mul_dawson_eq {z : ℝ} (hz : 0 < z) :
    z * dawson z = ∫ t in (0 : ℝ)..z ^ 2, exp (-(2 * t) + t ^ 2 / z ^ 2) := by
  let f : ℝ → ℝ := fun t => exp (-(2 * t) + t ^ 2 / z ^ 2)
  have he : dawson z = ∫ u in (0 : ℝ)..z, f (z * (z - u)) := by
    unfold dawson reflectedScale
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro u _
    change exp (u ^ 2) / exp (z ^ 2) = f (z * (z - u))
    rw [← exp_sub]
    dsimp [f]
    congr 1
    field_simp
    ring
  rw [he, intervalIntegral.integral_comp_sub_left (f := fun u => f (z * u)),
    sub_self, sub_zero, intervalIntegral.integral_comp_mul_left (f := f) hz.ne',
    smul_eq_mul, mul_zero, ← pow_two, ← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul]

private theorem dawson_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ dawson z := by
  rw [dawson]
  exact div_nonneg (by rw [← reflectedScale_zero]; exact strictMono_reflectedScale.monotone hz)
    (exp_pos _).le

private theorem dawson_le_self {z : ℝ} (hz : 0 ≤ z) : dawson z ≤ z := by
  rw [dawson, reflectedScale, ← intervalIntegral.integral_div]
  calc
    _ ≤ ∫ u in (0 : ℝ)..z, (1 : ℝ) := by
      apply intervalIntegral.integral_mono_on hz
        ((continuous_exp_sq.div_const _).intervalIntegrable 0 z) intervalIntegrable_const
      intro u hu
      apply (div_le_one (exp_pos _)).2
      exact exp_le_exp.mpr (by nlinarith [hu.1, hu.2, mul_nonneg hu.1 (sub_nonneg.mpr hu.2)])
    _ = z := by simp

private theorem dawson_exponent_le {t z : ℝ} (ht : t ∈ Icc 0 (z ^ 2)) :
    -(2 * t) + t ^ 2 / z ^ 2 ≤ -t := by
  by_cases hz : z = 0
  · simp_all
  · have h := (div_le_iff₀ (sq_pos_of_ne_zero hz)).2
      (mul_le_mul_of_nonneg_left ht.2 ht.1)
    linarith [show t ^ 2 / z ^ 2 ≤ t by simpa [pow_two] using h]

private theorem mul_dawson_le_one {z : ℝ} (hz : 0 < z) : z * dawson z ≤ 1 := by
  rw [mul_dawson_eq hz, intervalIntegral.integral_of_le (sq_nonneg z)]
  calc
    _ ≤ ∫ t in Ioc 0 (z ^ 2), exp (-t) := by
      refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc ?_
      · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
      · have h : IntegrableOn (fun t : ℝ => exp (-t)) (Ioi 0) := by
          simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
        exact h.mono_set Ioc_subset_Ioi_self
      · exact fun t ht => exp_le_exp.mpr (dawson_exponent_le ⟨ht.1.le, ht.2⟩)
    _ ≤ ∫ t in Ioi (0 : ℝ), exp (-t) := by
      apply setIntegral_mono_set
      · simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
      · exact ae_of_all _ fun t => (exp_pos (-t)).le
      · exact ae_of_all _ fun _ ht => ht.1
    _ = 1 := by simpa using integral_exp_mul_Ioi (a := -1) (by norm_num) 0

private theorem tendsto_mul_dawson : Tendsto (fun z => z * dawson z) atTop (𝓝 (1 / 2)) := by
  let f : ℝ → ℝ → ℝ := fun z t => (Ioc 0 (z ^ 2)).indicator
    (fun u => exp (-(2 * u) + u ^ 2 / z ^ 2)) t
  have hlim : Tendsto (fun z => ∫ t in Ioi (0 : ℝ), f z t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), exp (-(2 * t)))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => exp (-t))
    · filter_upwards with z
      exact (Continuous.aestronglyMeasurable (by fun_prop)).indicator measurableSet_Ioc
    · filter_upwards with z
      apply ae_of_all
      intro t
      by_cases ht : t ∈ Ioc 0 (z ^ 2)
      · simp only [f, indicator_of_mem ht, Real.norm_of_nonneg (exp_pos _).le]
        exact exp_le_exp.mpr (dawson_exponent_le ⟨ht.1.le, ht.2⟩)
      · simp [f, ht, (exp_pos _).le]
    · change IntegrableOn (fun t : ℝ => exp (-t)) (Ioi 0) volume
      simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have hsq : Tendsto (fun z : ℝ => z ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
      have hdiv : Tendsto (fun z : ℝ => t ^ 2 / z ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsq
      have h := (continuous_exp.tendsto _).comp (tendsto_const_nhds.add hdiv :
        Tendsto (fun z => -(2 * t) + t ^ 2 / z ^ 2) atTop (𝓝 (-(2 * t) + 0)))
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [hsq.eventually (eventually_ge_atTop t)] with z hz
      simp only [Function.comp_apply, f, indicator_of_mem (show t ∈ Ioc 0 (z ^ 2) from ⟨ht, hz⟩)]
  have hval : (∫ t in Ioi (0 : ℝ), exp (-(2 * t))) = 1 / 2 := by
    simpa [neg_mul] using integral_exp_mul_Ioi (a := -2) (by norm_num) 0
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with z hz
  rw [mul_dawson_eq hz, intervalIntegral.integral_of_le (sq_nonneg z)]
  dsimp only [f]
  have hinter : Ioi (0 : ℝ) ∩ Ioc 0 (z ^ 2) = Ioc 0 (z ^ 2) :=
    inter_eq_right.mpr Ioc_subset_Ioi_self
  rw [setIntegral_indicator measurableSet_Ioc, hinter]

private theorem integral_dawson_div :
    IntegrableOn (fun z => 2 * dawson z / z) (Ioi 0) ∧
      (∫ z in Ioi (0 : ℝ), 2 * dawson z / z) = π ^ ((3 : ℝ) / 2) / 2 := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let f : ℝ → ℝ → ℝ := fun t z => exp (-(1 - t ^ 2) * z ^ 2)
  let g : ℝ → ℝ := fun t => 1 / √(1 - t ^ 2)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 1) : HasDerivAt arcsin (g t) t :=
    hasDerivAt_arcsin (by linarith [ht.1]) ht.2.ne
  have hg0 (t : ℝ) : 0 ≤ g t := one_div_nonneg.mpr (sqrt_nonneg _)
  have hg : Integrable g μ :=
    (intervalIntegral.integrableOn_deriv_of_nonneg continuous_arcsin.continuousOn hd
      (fun t _ => hg0 t)).mono_set Ioo_subset_Ioc_self
  have hgv : (∫ t, g t ∂μ) = π / 2 := by
    rw [show μ = volume.restrict (Ioo 0 1) from rfl, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hint := intervalIntegral.intervalIntegrable_deriv_of_nonneg
      (g := arcsin) (g' := g) (a := 0) (b := 1)
      (by rw [uIcc_of_le zero_le_one]; exact continuous_arcsin.continuousOn)
      (by simpa only [min_eq_left zero_le_one, max_eq_right zero_le_one] using hd)
      (fun x _ => hg0 x)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      continuous_arcsin.continuousOn hd hint, arcsin_one, arcsin_zero, sub_zero]
  have hpos (t : ℝ) (ht : t ∈ Ioo 0 1) : 0 < 1 - t ^ 2 := by
    nlinarith [mul_pos ht.1 (sub_pos.mpr ht.2)]
  have hGaussian (t : ℝ) (ht : t ∈ Ioo 0 1) :
      (∫ z, f t z ∂ν) = (√π / 2) * g t := by
    change (∫ z in Ioi (0 : ℝ), exp (-(1 - t ^ 2) * z ^ 2)) = _
    rw [integral_gaussian_Ioi, sqrt_div pi_pos.le]
    simp only [g]
    ring
  have hprod : Integrable (Function.uncurry f) (μ.prod ν) := by
    refine (integrable_prod_iff (by
      exact (by fun_prop : Continuous (Function.uncurry f)).aestronglyMeasurable)).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (integrable_exp_neg_mul_sq (hpos t ht)).integrableOn
    · refine (hg.const_mul (√π / 2)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hnorm : (fun z => ‖f t z‖) = f t := by
        funext z
        exact Real.norm_of_nonneg (exp_pos _).le
      change √π / 2 * g t = ∫ z, ‖f t z‖ ∂ν
      rw [hnorm, hGaussian t ht]
  have hinner (z : ℝ) (hz : 0 < z) : (∫ t, f t z ∂μ) = dawson z / z := by
    change (∫ t in Ioo (0 : ℝ) 1, f t z) = _
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hf (t : ℝ) : f t z = exp ((z * t) ^ 2) / exp (z ^ 2) := by
      change exp (-(1 - t ^ 2) * z ^ 2) = _
      rw [← exp_sub]
      congr 1
      ring
    simp_rw [hf, intervalIntegral.integral_div]
    rw [intervalIntegral.integral_comp_mul_left (f := fun u : ℝ => exp (u ^ 2)) hz.ne',
      mul_zero, mul_one, smul_eq_mul, ← reflectedScale, dawson]
    ring
  constructor
  · refine (hprod.integral_prod_right.const_mul 2).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    change 2 * (∫ t, f t z ∂μ) = 2 * dawson z / z
    rw [hinner z hz, mul_div_assoc]
  calc
    _ = 2 * (∫ z, ∫ t, f t z ∂μ ∂ν) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      rw [hinner z hz, mul_div_assoc]
    _ = 2 * (∫ t, ∫ z, f t z ∂ν ∂μ) := by rw [integral_integral_swap hprod]
    _ = 2 * (∫ t, (√π / 2) * g t ∂μ) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hGaussian t ht
    _ = _ := by
      rw [integral_const_mul, hgv]
      have hexp : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
      rw [hexp, rpow_add pi_pos, rpow_one, ← sqrt_eq_rpow]
      ring

private theorem sweepMeanTime_dominant {a : ℝ} (ha : 0 < a) :
    a * sweepMeanTime (a ^ 2) 1 =
      ∫ z in (0 : ℝ)..a,
        2 * dawson z / (z * (1 - z / a)) * (1 - reflectedScale z / reflectedScale a) := by
  have h := intervalIntegral.integral_comp_sub_div
    (sweepGreen (a ^ 2) 1 0) (a := 0) (b := a) ha.ne' 1
  simp only [div_self ha.ne', zero_div, sub_zero, sub_self, smul_eq_mul] at h
  rw [sweepMeanTime, ← h]
  simp only [intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ hz => sweepGreen_dominant_zero hz

private theorem dawson_le_inv {z : ℝ} (hz : 0 < z) : dawson z ≤ z⁻¹ := by
  rw [← one_div]
  exact (le_div_iff₀ hz).2 (by simpa only [mul_comm] using mul_dawson_le_one hz)

private theorem monotoneOn_reflectedScale_mul_exp :
    MonotoneOn (fun z => reflectedScale z * exp (-(z ^ 2 / 2))) (Ici 0) := by
  have hd (z : ℝ) : HasDerivAt (fun x : ℝ => exp (-(x ^ 2 / 2)))
      (-z * exp (-(z ^ 2 / 2))) z := by
    have h : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-z) z := by
      convert (((hasDerivAt_id z).pow 2).div_const 2).neg using 1
      · rfl
      · change -z = -(2 * z ^ 1 * 1 / 2)
        ring
    convert h.exp using 1
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · have hc : Continuous reflectedScale :=
      continuous_iff_continuousAt.mpr fun z => (hasDerivAt_reflectedScale z).continuousAt
    exact (hc.mul (by fun_prop)).continuousOn
  · exact fun z _ =>
      ((hasDerivAt_reflectedScale z).mul (hd z)).differentiableAt.differentiableWithinAt
  · intro z hz
    have hzpos : 0 < z := by simpa only [interior_Ici, mem_Ioi] using hz
    rw [((hasDerivAt_reflectedScale z).fun_mul (hd z)).deriv]
    have h := mul_dawson_le_one hzpos
    rw [dawson, ← mul_div_assoc, div_le_iff₀ (exp_pos _), one_mul] at h
    convert mul_nonneg (sub_nonneg.mpr h) (exp_pos (-(z ^ 2 / 2))).le using 1
    ring

/-- The reflected scale ratio is exponentially small away from the entrance endpoint. -/
private theorem reflectedScale_div_le_exp {a z : ℝ} (ha : 0 < a) (hz : z ∈ Icc 0 a) :
    reflectedScale z / reflectedScale a ≤ exp (-(a * (a - z) / 2)) := by
  have h := monotoneOn_reflectedScale_mul_exp
    (show z ∈ Ici 0 from hz.1) (show a ∈ Ici 0 from ha.le) hz.2
  have hh : reflectedScale z / reflectedScale a ≤ exp (-(a ^ 2 / 2)) / exp (-(z ^ 2 / 2)) := by
    apply (div_le_div_iff₀ (reflectedScale_pos ha) (exp_pos _)).2
    simpa only [mul_comm] using h
  rw [← exp_sub] at hh
  refine hh.trans (exp_le_exp.mpr ?_)
  nlinarith [mul_nonneg hz.1 (sub_nonneg.mpr hz.2)]

private theorem eventually_mul_dawson_ge :
    ∀ᶠ a : ℝ in atTop, 1 / 4 ≤ a * dawson a :=
  tendsto_mul_dawson.eventually
    (mem_of_superset (Ioi_mem_nhds (show (1 : ℝ) / 4 < 1 / 2 by norm_num))
      fun _ hx => le_of_lt hx)

private theorem one_sub_reflectedScale_div_le {a z : ℝ} (ha : 0 < a) (hz : z ∈ Icc 0 a)
    (hlower : 1 / 4 ≤ a * dawson a) :
    1 - reflectedScale z / reflectedScale a ≤ 4 * a * (a - z) := by
  have hInt : reflectedScale a - reflectedScale z ≤ (a - z) * exp (a ^ 2) := by
    rw [reflectedScale, reflectedScale, intervalIntegral.integral_interval_sub_left
      (continuous_exp_sq.intervalIntegrable _ _) (continuous_exp_sq.intervalIntegrable _ _)]
    refine (intervalIntegral.integral_mono_on (g := fun _ => exp (a ^ 2)) hz.2
      (continuous_exp_sq.intervalIntegrable _ _) intervalIntegrable_const ?_).trans_eq ?_
    · intro t ht
      exact exp_le_exp.mpr (by
        nlinarith [mul_nonneg (add_nonneg (hz.1.trans ht.1) ha.le) (sub_nonneg.mpr ht.2)])
    · simp
  have hF : 0 < reflectedScale a := reflectedScale_pos ha
  have he : exp (a ^ 2) ≤ 4 * a * reflectedScale a := by
    rw [dawson, ← mul_div_assoc, le_div_iff₀ (exp_pos _)] at hlower
    linarith
  have h := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hz.2)
  rw [one_sub_div hF.ne', div_le_iff₀ hF]
  calc
    _ ≤ (a - z) * exp (a ^ 2) := hInt
    _ ≤ (a - z) * (4 * a * reflectedScale a) := h
    _ = _ := by ring

private theorem reflectedScale_div_nonneg_and_le_one {a z : ℝ} (ha : 0 < a) (hz : z ∈ Icc 0 a) :
    0 ≤ reflectedScale z / reflectedScale a ∧ reflectedScale z / reflectedScale a ≤ 1 := by
  have hFa := reflectedScale_pos ha
  exact ⟨div_nonneg
    (by rw [← reflectedScale_zero]; exact strictMono_reflectedScale.monotone hz.1) hFa.le,
    (div_le_one hFa).mpr (strictMono_reflectedScale.monotone hz.2)⟩

private theorem continuous_reflectedScale : Continuous reflectedScale :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_reflectedScale z).continuousAt

private theorem continuous_dawson : Continuous dawson :=
  continuous_reflectedScale.div continuous_exp_sq (fun z => (exp_pos (z ^ 2)).ne')

/-- The correction kernel that results from expanding the factor `(1 - z / a)⁻¹`. -/
private noncomputable def meanCorrection (a z : ℝ) : ℝ :=
  2 * dawson z * (1 - reflectedScale z / reflectedScale a) / (1 - z / a)

private theorem meanCorrection_nonneg {a z : ℝ} (hz : z ∈ Ioo 0 a) :
    0 ≤ meanCorrection a z := by
  have ha : 0 < a := hz.1.trans hz.2
  have hr := reflectedScale_div_nonneg_and_le_one ha ⟨hz.1.le, hz.2.le⟩
  exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two (dawson_nonneg hz.1.le))
    (sub_nonneg.mpr hr.2)) (sub_nonneg.mpr ((div_le_one ha).mpr hz.2.le))

private theorem meanCorrection_le {a z : ℝ} (hz : z ∈ Ioo 0 a)
    (hlower : 1 / 4 ≤ a * dawson a) : meanCorrection a z ≤ 8 * a ^ 2 * dawson z := by
  have ha : 0 < a := hz.1.trans hz.2
  have h := one_sub_reflectedScale_div_le ha ⟨hz.1.le, hz.2.le⟩ hlower
  have hd : 0 < 1 - z / a := sub_pos.mpr ((div_lt_one ha).mpr hz.2)
  rw [meanCorrection, div_le_iff₀ hd]
  calc
    _ ≤ 2 * dawson z * (4 * a * (a - z)) :=
      mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two (dawson_nonneg hz.1.le))
    _ = _ := by field_simp; ring

private theorem continuousOn_meanCorrection (a : ℝ) :
    ContinuousOn (meanCorrection a) (Ioo 0 a) := by
  unfold meanCorrection
  have h := (continuous_dawson.const_mul 2).mul
    ((continuous_const (y := (1 : ℝ))).sub (continuous_reflectedScale.div_const (reflectedScale a)))
  exact h.continuousOn.div (by fun_prop) fun z hz =>
    (sub_pos.mpr ((div_lt_one (hz.1.trans hz.2)).mpr hz.2)).ne'

private theorem intervalIntegrable_meanCorrection {a : ℝ} (ha : 0 < a)
    (hlower : 1 / 4 ≤ a * dawson a) : IntervalIntegrable (meanCorrection a) volume 0 a := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le]
  refine Integrable.of_bound
    ((continuousOn_meanCorrection a).aestronglyMeasurable measurableSet_Ioo) (8 * a ^ 2 * a) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  rw [Real.norm_of_nonneg (meanCorrection_nonneg hz)]
  exact (meanCorrection_le hz hlower).trans
    (mul_le_mul_of_nonneg_left ((dawson_le_self hz.1.le).trans hz.2.le) (by positivity))

private theorem tendsto_reflectedScale_div_of_gap {z : ℝ → ℝ}
    (hz : ∀ᶠ a in atTop, z a ∈ Icc 0 a)
    (hgap : Tendsto (fun a => a * (a - z a)) atTop atTop) :
    Tendsto (fun a => reflectedScale (z a) / reflectedScale a) atTop (𝓝 0) := by
  have hgap' : Tendsto (fun a => a * (a - z a) / 2) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : 0 < (1 / 2 : ℝ))).mpr
      hgap |>.congr (fun a => by ring)
  have hupper : Tendsto (fun a => exp (-(a * (a - z a) / 2))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hgap')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hz, eventually_gt_atTop 0] with a hza ha
    exact (reflectedScale_div_nonneg_and_le_one ha hza).1
  · filter_upwards [hz, eventually_gt_atTop 0] with a hza ha
    exact reflectedScale_div_le_exp ha hza

private theorem integral_rpow_substitution {a l r : ℝ} (ha : 1 < a) (hlr : l ≤ r)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (a ^ l) (a ^ r))) :
    (∫ z in a ^ l..a ^ r, f z) / log a = ∫ t in l..r, f (a ^ t) * a ^ t := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => a ^ u) (log a * a ^ t) t := by
    simpa only [rpow_def_of_pos ha0, mul_comm, id_eq, one_mul, mul_one] using
      (((hasDerivAt_id t).const_mul (log a)).exp)
  have hc : Continuous (fun t : ℝ => log a * a ^ t) := by
    simp_rw [rpow_def_of_pos ha0]
    fun_prop
  have he := intervalIntegral.integral_comp_mul_deriv'
    (a := l) (b := r) (f := fun t => a ^ t) (f' := fun t => log a * a ^ t)
    (g := f) (fun t _ => hd t) hc.continuousOn (hf.mono ?_)
  · apply (div_eq_iff (log_pos ha).ne').2
    rw [← he, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [Function.comp_apply]
    ring
  · rw [uIcc_of_le hlr]
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨rpow_le_rpow_of_exponent_le ha.le ht.1, rpow_le_rpow_of_exponent_le ha.le ht.2⟩

/-- On the logarithmic coordinate interval the normalized kernels have a bounded majorant. -/
private theorem tendsto_integral_moving_endpoint {l r B : ℝ} (hlr : l < r)
    {b : ℝ → ℝ} (hb : Tendsto b atTop (𝓝 r)) (hb_le : ∀ᶠ a in atTop, b a < r)
    {f : ℝ → ℝ → ℝ}
    (hm : ∀ᶠ a in atTop, AEStronglyMeasurable (f a) (volume.restrict (Ioo l r)))
    (hB : ∀ᶠ a in atTop, ∀ t ∈ Ioc l (b a), ‖f a t‖ ≤ B)
    (hB0 : 0 ≤ B) (hf : ∀ t ∈ Ioo l r, Tendsto (fun a => f a t) atTop (𝓝 1)) :
    Tendsto (fun a => ∫ t in l..b a, f a t) atTop (𝓝 (r - l)) := by
  have hlim : Tendsto (fun a => ∫ t in Ioo l r, (Ioc l (b a)).indicator (f a) t) atTop
      (𝓝 (∫ _ in Ioo l r, (1 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
      (integrable_const B) ?_
    · filter_upwards [hm] with a ha
      exact ha.indicator measurableSet_Ioc
    · filter_upwards [hB] with a ha
      exact ae_of_all _ fun t => by
        by_cases ht : t ∈ Ioc l (b a)
        · simpa only [indicator_of_mem ht] using ha t ht
        · simpa only [indicator_of_notMem ht, norm_zero] using hB0
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      refine (hf t ht).congr' ?_
      filter_upwards [hb.eventually (Ioi_mem_nhds ht.2)] with a hta
      exact (indicator_of_mem (show t ∈ Ioc l (b a) from ⟨ht.1, hta.le⟩) _).symm
  have hv : (∫ _ in Ioo l r, (1 : ℝ)) = r - l := by simp [hlr.le]
  rw [hv] at hlim
  refine hlim.congr' ?_
  filter_upwards [hb_le, hb.eventually (Ioi_mem_nhds hlr)] with a hle hlt
  have he : Ioo l r ∩ Ioc l (b a) = Ioc l (b a) :=
    inter_eq_right.mpr fun _ hx => ⟨hx.1, hx.2.trans_lt hle⟩
  rw [intervalIntegral.integral_of_le hlt.le, setIntegral_indicator measurableSet_Ioc, he]

private theorem tendsto_rpow_div_self {t : ℝ} (ht : t < 1) :
    Tendsto (fun a : ℝ => a ^ t / a) atTop (𝓝 0) := by
  refine (tendsto_rpow_neg_atTop (sub_pos.mpr ht)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  rw [neg_sub, rpow_sub_one ha.ne']

private theorem rpow_log_half {a : ℝ} (ha : 2 < a) :
    a ^ (log (a / 2) / log a) = a / 2 := by
  have ha1 : 1 < a := by linarith
  have he : log a * (log (a / 2) / log a) = log (a / 2) := by
    field_simp [(log_pos ha1).ne']
  rw [rpow_def_of_pos (zero_lt_one.trans ha1), he, exp_log (by positivity)]

private theorem rpow_mem_Icc_half {a l t : ℝ} (ha : 2 < a)
    (ht : t ∈ Icc l (log (a / 2) / log a)) :
    a ^ t ∈ Icc (a ^ l) (a / 2) := by
  have ha1 : 1 < a := by linarith
  have hhi := rpow_log_half ha
  exact ⟨rpow_le_rpow_of_exponent_le ha1.le ht.1,
    hhi ▸ rpow_le_rpow_of_exponent_le ha1.le ht.2⟩

private theorem tendsto_log_half_div_log :
    Tendsto (fun a : ℝ => log (a / 2) / log a) atTop (𝓝 1) := by
  have h : Tendsto (fun a : ℝ => log 2 / log a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  refine (by simpa only [sub_zero] using tendsto_const_nhds.sub h :
    Tendsto (fun a => 1 - log 2 / log a) atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with a ha
  rw [log_div (zero_lt_one.trans ha).ne' two_ne_zero, sub_div, div_self (log_pos ha).ne']

private theorem eventually_log_half_div_log_lt_one :
    ∀ᶠ a : ℝ in atTop, log (a / 2) / log a < 1 := by
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with a ha
  have ha1 : 1 < a := by linarith
  exact (div_lt_one (log_pos ha1)).2 (log_lt_log (by positivity) (by linarith))

private theorem rpow_eventually_le_half {t : ℝ} (ht : t < 1) :
    ∀ᶠ a : ℝ in atTop, a ^ t ≤ a / 2 := by
  filter_upwards [(tendsto_rpow_div_self ht).eventually (Iio_mem_nhds
    (show (0 : ℝ) < 1 / 2 by norm_num)), eventually_gt_atTop (0 : ℝ)] with a h ha
  exact (div_le_iff₀ ha).mp h.le |>.trans_eq (by ring)

private theorem tendsto_half_atTop : Tendsto (fun a : ℝ => a / 2) atTop atTop :=
  ((tendsto_const_mul_atTop_of_pos (by norm_num : 0 < (1 / 2 : ℝ))).mpr tendsto_id).congr
    fun a => by change (1 / 2) * a = a / 2; ring

private theorem tendsto_scaled_gap_atTop {z : ℝ → ℝ}
    (hz : ∀ᶠ a in atTop, z a ≤ a / 2) :
    Tendsto (fun a => a * (a - z a)) atTop atTop := by
  have h : Tendsto (fun a : ℝ => a ^ 2 / 2) atTop atTop :=
    tendsto_half_atTop.comp (tendsto_pow_atTop (by decide))
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [hz, eventually_gt_atTop (0 : ℝ)] with a hza ha
  nlinarith [mul_le_mul_of_nonneg_left hza ha.le]

private theorem tendsto_left_log_kernel {t : ℝ} (ht : t ∈ Ioo 0 1) :
    Tendsto (fun a : ℝ => meanCorrection a (a ^ t) * a ^ t) atTop (𝓝 1) := by
  have hz := tendsto_rpow_atTop ht.1
  have hhalf := rpow_eventually_le_half ht.2
  have hr := tendsto_reflectedScale_div_of_gap (z := fun a => a ^ t)
    (by filter_upwards [hhalf, eventually_gt_atTop (0 : ℝ)] with a h ha
        exact ⟨(rpow_pos_of_pos ha _).le, h.trans (by linarith)⟩)
    (tendsto_scaled_gap_atTop hhalf)
  have h := (((tendsto_mul_dawson.comp hz).const_mul 2).mul
    ((tendsto_const_nhds (x := 1)).sub hr)).div
    ((tendsto_const_nhds (x := 1)).sub (tendsto_rpow_div_self ht.2))
    (by norm_num : (1 : ℝ) - 0 ≠ 0)
  norm_num at h
  refine h.congr fun a => ?_
  simp only [Pi.div_apply, meanCorrection]
  ring

private theorem tendsto_right_log_kernel {t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    Tendsto (fun a : ℝ => meanCorrection a (a - a ^ t) * a ^ t) atTop (𝓝 1) := by
  let z : ℝ → ℝ := fun a => a - a ^ t
  have hhalf := rpow_eventually_le_half ht.2
  have hz : Tendsto z atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_half_atTop
    filter_upwards [hhalf] with a ha
    change a / 2 ≤ a - a ^ t
    linarith
  have hgap : Tendsto (fun a => a * (a - z a)) atTop atTop := by
    refine (tendsto_rpow_atTop (show 0 < 1 + t by linarith [ht.1])).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    rw [rpow_add ha, rpow_one]
    simp [z]
  have hr := tendsto_reflectedScale_div_of_gap (z := z)
    (by filter_upwards [hhalf, eventually_gt_atTop (0 : ℝ)] with a h ha
        exact ⟨by dsimp [z]; linarith, sub_le_self _ (rpow_pos_of_pos ha _).le⟩) hgap
  have hza : Tendsto (fun a => z a / a) atTop (𝓝 1) := by
    refine (by simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_rpow_div_self ht.2) :
      Tendsto (fun a : ℝ => 1 - a ^ t / a) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    dsimp only [z]
    rw [sub_div, div_self ha.ne']
  have h := (((tendsto_mul_dawson.comp hz).div hza one_ne_zero).const_mul 2).mul
    ((tendsto_const_nhds (x := 1)).sub hr)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [hhalf, eventually_gt_atTop (0 : ℝ)] with a hhalf ha
  have hza0 : 0 < z a := by dsimp [z]; linarith
  have hp : 0 < a ^ t := rpow_pos_of_pos ha _
  have hd : 0 < 1 - z a / a :=
    sub_pos.mpr ((div_lt_one ha).2 (sub_lt_self _ hp))
  simp only [meanCorrection]
  change 2 * (z a * dawson (z a) / (z a / a)) * (1 - reflectedScale (z a) / reflectedScale a) = _
  have he : 1 - z a / a = a ^ t / a := by
    dsimp [z]
    rw [sub_div, div_self ha.ne', sub_sub_cancel]
  rw [he]
  field_simp
  ring

private theorem measurable_meanCorrection (a : ℝ) : Measurable (meanCorrection a) := by
  have hS : Measurable reflectedScale := continuous_reflectedScale.measurable
  have hd : Measurable dawson := continuous_dawson.measurable
  unfold meanCorrection
  fun_prop

private theorem meanCorrection_mul_le_four {a z : ℝ} (hz : 0 < z) (ha : 0 < a)
    (hh : z ≤ a / 2) : meanCorrection a z * z ≤ 4 := by
  have hza : z < a := hh.trans_lt (by linarith)
  have hr := reflectedScale_div_nonneg_and_le_one ha ⟨hz.le, hza.le⟩
  have hd : 0 < 1 - z / a := sub_pos.mpr ((div_lt_one ha).mpr hza)
  have hhalf : z / a ≤ 1 / 2 := (div_le_iff₀ ha).2 (by linarith)
  unfold meanCorrection
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  calc
    _ ≤ 2 * dawson z * 1 * z :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_self 1 hr.1)
          (mul_nonneg zero_le_two (dawson_nonneg hz.le))) hz.le
    _ ≤ 2 := by nlinarith [mul_dawson_le_one hz]
    _ ≤ _ := by linarith

private theorem meanCorrection_reflect_mul_eq {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    meanCorrection a (a - d) * d =
      2 * a * dawson (a - d) * (1 - reflectedScale (a - d) / reflectedScale a) := by
  have he : 1 - (a - d) / a = d / a := by rw [sub_div, div_self ha.ne', sub_sub_cancel]
  unfold meanCorrection
  rw [he]
  field_simp

private theorem meanCorrection_reflect_mul_le_four {a d : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hh : d ≤ a / 2) : meanCorrection a (a - d) * d ≤ 4 := by
  have hz : 0 < a - d := by linarith
  have hr := reflectedScale_div_nonneg_and_le_one ha ⟨hz.le, sub_le_self _ hd.le⟩
  rw [meanCorrection_reflect_mul_eq ha hd]
  calc
    _ ≤ 2 * a * dawson (a - d) * 1 :=
      mul_le_mul_of_nonneg_left (sub_le_self 1 hr.1)
        (mul_nonneg (mul_nonneg zero_le_two ha.le) (dawson_nonneg hz.le))
    _ ≤ 2 * a * (a - d)⁻¹ := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left (dawson_le_inv hz) (mul_nonneg zero_le_two ha.le)
    _ ≤ 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hz]
      linarith

private theorem tendsto_meanCorrection_left :
    Tendsto (fun a : ℝ => (∫ z in (1 : ℝ)..a / 2, meanCorrection a z) / log a)
      atTop (𝓝 1) := by
  let b : ℝ → ℝ := fun a => log (a / 2) / log a
  have hm (a : ℝ) (ha : 2 < a) : Continuous (fun t : ℝ => a ^ t) := by
    simp_rw [rpow_def_of_pos (by linarith : 0 < a)]
    fun_prop
  have h := tendsto_integral_moving_endpoint (l := 0) (r := 1) (B := 4) (b := b)
    (f := fun a t => meanCorrection a (a ^ t) * a ^ t) zero_lt_one
    tendsto_log_half_div_log eventually_log_half_div_log_lt_one ?_ ?_ (by norm_num)
    (fun _ ht => tendsto_left_log_kernel ht)
  · rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with a ha
    have ha1 : 1 < a := by linarith
    have hb0 : 0 ≤ b a := div_nonneg (log_nonneg (by linarith)) (log_pos ha1).le
    have htop : a ^ b a = a / 2 := rpow_log_half ha
    have hc : ContinuousOn (meanCorrection a) (Icc (a ^ (0 : ℝ)) (a ^ b a)) := by
      apply (continuousOn_meanCorrection a).mono
      rw [rpow_zero, htop]
      intro z hz
      exact ⟨zero_lt_one.trans_le hz.1, hz.2.trans_lt (by linarith)⟩
    rw [← integral_rpow_substitution ha1 hb0 hc, rpow_zero, htop]
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with a ha
    exact (((measurable_meanCorrection a).comp (hm a ha).measurable).mul
      (hm a ha).measurable).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with a ha
    intro t ht
    have ha0 : 0 < a := by linarith
    have h := rpow_mem_Icc_half ha (show t ∈ Icc 0 (b a) from ⟨ht.1.le, ht.2⟩)
    have hz : 0 < a ^ t := rpow_pos_of_pos ha0 _
    rw [Real.norm_of_nonneg (mul_nonneg (meanCorrection_nonneg
      ⟨hz, h.2.trans_lt (by linarith)⟩) hz.le)]
    exact meanCorrection_mul_le_four hz ha0 h.2

private theorem tendsto_meanCorrection_right :
    Tendsto (fun a : ℝ => (∫ z in a / 2..a - a⁻¹, meanCorrection a z) / log a)
      atTop (𝓝 2) := by
  let b : ℝ → ℝ := fun a => log (a / 2) / log a
  have hm (a : ℝ) (ha : 2 < a) : Continuous (fun t : ℝ => a ^ t) := by
    simp_rw [rpow_def_of_pos (by linarith : 0 < a)]
    fun_prop
  have h := tendsto_integral_moving_endpoint (l := -1) (r := 1) (B := 4) (b := b)
    (f := fun a t => meanCorrection a (a - a ^ t) * a ^ t) (by norm_num)
    tendsto_log_half_div_log eventually_log_half_div_log_lt_one ?_ ?_ (by norm_num)
    (fun _ ht => tendsto_right_log_kernel ht)
  · norm_num at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with a ha
    have ha1 : 1 < a := by linarith
    have hb0 : 0 ≤ b a := div_nonneg (log_nonneg (by linarith)) (log_pos ha1).le
    have htop : a ^ b a = a / 2 := rpow_log_half ha
    have hc : ContinuousOn (fun z => meanCorrection a (a - z)) (Icc (a ^ (-1 : ℝ)) (a ^ b a)) := by
      apply (continuousOn_meanCorrection a).comp (continuous_const.sub continuous_id).continuousOn
      rw [rpow_neg_one, htop]
      intro z hz
      have hpos := (inv_pos.mpr (zero_lt_one.trans ha1)).trans_le hz.1
      change a - z ∈ Ioo 0 a
      exact ⟨by linarith [hz.2], sub_lt_self _ hpos⟩
    rw [← integral_rpow_substitution ha1 (by linarith) hc, rpow_neg_one, htop,
      intervalIntegral.integral_comp_sub_left (f := meanCorrection a)]
    rw [show a - a / 2 = a / 2 by ring]
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with a ha
    exact (((measurable_meanCorrection a).comp
      (measurable_const.sub (hm a ha).measurable)).mul (hm a ha).measurable).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with a ha
    intro t ht
    have ha0 : 0 < a := by linarith
    have h := rpow_mem_Icc_half ha (show t ∈ Icc (-1) (b a) from ⟨ht.1.le, ht.2⟩)
    have hd : 0 < a ^ t := rpow_pos_of_pos ha0 _
    rw [Real.norm_of_nonneg (mul_nonneg (meanCorrection_nonneg
      ⟨by linarith [h.2], sub_lt_self _ hd⟩) hd.le)]
    exact meanCorrection_reflect_mul_le_four hd ha0 h.2

private theorem tendsto_bounded_div_log {f : ℝ → ℝ} {B : ℝ}
    (hb : ∀ᶠ a in atTop, 0 ≤ f a ∧ f a ≤ B) :
    Tendsto (fun a => f a / log a) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop tendsto_log_atTop :
    Tendsto (fun a : ℝ => B / log a) atTop (𝓝 0))
  · filter_upwards [hb, eventually_gt_atTop (1 : ℝ)] with a h ha
    exact div_nonneg h.1 (log_pos ha).le
  · filter_upwards [hb, eventually_gt_atTop (1 : ℝ)] with a h ha
    exact div_le_div_of_nonneg_right h.2 (log_pos ha).le

private theorem intervalIntegral_nonneg_Ioo {f : ℝ → ℝ} {l r : ℝ} (hlr : l ≤ r)
    (hf : ∀ z ∈ Ioo l r, 0 ≤ f z) : 0 ≤ ∫ z in l..r, f z := by
  rw [intervalIntegral.integral_of_le hlr, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo hf

private theorem meanCorrection_left_end_le {a : ℝ} (ha : 2 < a)
    (hi : IntervalIntegrable (meanCorrection a) volume 0 1) :
    (∫ z in (0 : ℝ)..1, meanCorrection a z) ≤ 4 := by
  have ha0 : 0 < a := by linarith
  calc
    _ ≤ ∫ z in (0 : ℝ)..1, (4 : ℝ) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hi
        intervalIntegrable_const fun z hz => ?_
      have hza : z < a := hz.2.trans (by linarith)
      have hr := reflectedScale_div_nonneg_and_le_one ha0 ⟨hz.1.le, hza.le⟩
      have hd : 0 < 1 - z / a := sub_pos.mpr ((div_lt_one ha0).mpr hza)
      have hhalf : z / a ≤ 1 / 2 := (div_le_iff₀ ha0).2 (by linarith [hz.2])
      rw [meanCorrection, div_le_iff₀ hd]
      calc
        _ ≤ 2 * dawson z * 1 := mul_le_mul_of_nonneg_left (sub_le_self 1 hr.1)
          (mul_nonneg zero_le_two (dawson_nonneg hz.1.le))
        _ ≤ 2 := by linarith [(dawson_le_self hz.1.le).trans hz.2.le]
        _ ≤ _ := by linarith
    _ = 4 := by simp

private theorem inv_le_half {a : ℝ} (ha : 2 < a) : a⁻¹ ≤ a / 2 := by
  have ha0 : 0 < a := by linarith
  rw [← one_div, div_le_iff₀ ha0]
  nlinarith

private theorem meanCorrection_right_end_le {a : ℝ} (ha : 2 < a)
    (hd : 1 / 4 ≤ a * dawson a)
    (hi : IntervalIntegrable (meanCorrection a) volume (a - a⁻¹) a) :
    (∫ z in a - a⁻¹..a, meanCorrection a z) ≤ 16 := by
  have ha0 : 0 < a := by linarith
  have hle : a - a⁻¹ ≤ a := sub_le_self _ (inv_nonneg.mpr ha0.le)
  calc
    _ ≤ ∫ z in a - a⁻¹..a, (16 * a) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hle hi
        intervalIntegrable_const fun z hz => ?_
      have hh : a / 2 ≤ z := by linarith [inv_le_half ha, hz.1]
      have hz0 : 0 < z := by linarith
      have hb := (meanCorrection_le ⟨hz0, hz.2⟩ hd).trans
        (mul_le_mul_of_nonneg_left (dawson_le_inv hz0) (by positivity))
      refine hb.trans ?_
      rw [← div_eq_mul_inv, div_le_iff₀ hz0]
      nlinarith [mul_le_mul_of_nonneg_left hh ha0.le]
    _ = 16 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [show a - (a - a⁻¹) = a⁻¹ by ring]
      field_simp

private theorem tendsto_meanCorrection :
    Tendsto (fun a : ℝ => (∫ z in (0 : ℝ)..a, meanCorrection a z) / log a) atTop (𝓝 3) := by
  have h1 : Tendsto (fun a : ℝ => (∫ z in (0 : ℝ)..1, meanCorrection a z) / log a)
      atTop (𝓝 0) := by
    apply tendsto_bounded_div_log (B := 4)
    filter_upwards [eventually_gt_atTop (2 : ℝ), eventually_mul_dawson_ge] with a ha hd
    have hi := intervalIntegrable_meanCorrection (by linarith : 0 < a) hd
    have hi' : IntervalIntegrable (meanCorrection a) volume 0 1 :=
      hi.mono_set (by
        rw [uIcc_of_le zero_le_one, uIcc_of_le (show 0 ≤ a by linarith)]
        exact Icc_subset_Icc_right (by linarith))
    exact ⟨intervalIntegral_nonneg_Ioo zero_le_one
      (fun z hz => meanCorrection_nonneg ⟨hz.1, hz.2.trans (by linarith)⟩),
      meanCorrection_left_end_le ha hi'⟩
  have h2 : Tendsto (fun a : ℝ => (∫ z in a - a⁻¹..a, meanCorrection a z) / log a)
      atTop (𝓝 0) := by
    apply tendsto_bounded_div_log (B := 16)
    filter_upwards [eventually_gt_atTop (2 : ℝ), eventually_mul_dawson_ge] with a ha hd
    have ha0 : 0 < a := by linarith
    have hle : a - a⁻¹ ≤ a := sub_le_self _ (inv_nonneg.mpr ha0.le)
    have hge : 0 ≤ a - a⁻¹ := by linarith [inv_le_half ha]
    have hi' := (intervalIntegrable_meanCorrection ha0 hd).mono_set (by
      rw [uIcc_of_le hle, uIcc_of_le ha0.le]
      exact Icc_subset_Icc_left hge)
    exact ⟨intervalIntegral_nonneg_Ioo hle
      (fun z hz => meanCorrection_nonneg ⟨lt_of_le_of_lt hge hz.1, hz.2⟩),
      meanCorrection_right_end_le ha hd hi'⟩
  have h := ((h1.add tendsto_meanCorrection_left).add tendsto_meanCorrection_right).add h2
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ), eventually_mul_dawson_ge] with a ha hd
  have ha0 : 0 < a := by linarith
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have h12 : 1 ≤ a / 2 := by linarith
  have h23 : a / 2 ≤ a - a⁻¹ := by linarith [inv_le_half ha]
  have h34 : a - a⁻¹ ≤ a := sub_le_self _ (inv_nonneg.mpr ha0.le)
  have hi := intervalIntegrable_meanCorrection ha0 hd
  have hs (x y : ℝ) (h0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ a) :
      IntervalIntegrable (meanCorrection a) volume x y :=
    hi.mono_set (by rw [uIcc_of_le hxy, uIcc_of_le ha0.le]; exact Icc_subset_Icc h0 hy)
  simp only [← add_div]
  rw [intervalIntegral.integral_add_adjacent_intervals
      (hs 0 1 le_rfl h01 (h12.trans (h23.trans h34)))
      (hs 1 _ h01 h12 (h23.trans h34)),
    intervalIntegral.integral_add_adjacent_intervals
      (hs 0 _ le_rfl (h01.trans h12) (h23.trans h34))
      (hs _ _ (h01.trans h12) h23 h34),
    intervalIntegral.integral_add_adjacent_intervals
      (hs 0 _ le_rfl (h01.trans (h12.trans h23)) h34)
      (hs _ a (h01.trans (h12.trans h23)) h34 le_rfl)]

private noncomputable def limitingMeanKernel (z : ℝ) : ℝ :=
  2 * dawson z / z

private noncomputable def meanKernel (a z : ℝ) : ℝ :=
  2 * dawson z / (z * (1 - z / a)) * (1 - reflectedScale z / reflectedScale a)

private noncomputable def scaleRatioCorrection (a z : ℝ) : ℝ :=
  limitingMeanKernel z * (reflectedScale z / reflectedScale a)

private theorem limitingMeanKernel_nonneg {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ limitingMeanKernel z :=
  div_nonneg (mul_nonneg zero_le_two (dawson_nonneg hz)) hz

private theorem limitingMeanKernel_le_two {z : ℝ} (hz : 0 < z) :
    limitingMeanKernel z ≤ 2 :=
  (div_le_iff₀ hz).2 (mul_le_mul_of_nonneg_left (dawson_le_self hz.le) zero_le_two)

private theorem limitingMeanKernel_le_inv_sq {z : ℝ} (hz : 0 < z) :
    limitingMeanKernel z ≤ 2 / z ^ 2 := by
  unfold limitingMeanKernel
  calc
    _ ≤ 2 * z⁻¹ / z := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (dawson_le_inv hz) zero_le_two) hz.le
    _ = _ := by field_simp

private theorem integral_meanKernel_split {a : ℝ} (ha : 0 < a)
    (hc : IntervalIntegrable (meanCorrection a) volume 0 a)
    (hr : IntervalIntegrable (scaleRatioCorrection a) volume 0 a) :
    a * sweepMeanTime (a ^ 2) 1 =
      (∫ z in (0 : ℝ)..a, limitingMeanKernel z) +
        (∫ z in (0 : ℝ)..a, meanCorrection a z) / a -
        ∫ z in (0 : ℝ)..a, scaleRatioCorrection a z := by
  have hb : IntervalIntegrable limitingMeanKernel volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).2
      (integral_dawson_div.1.mono_set Ioo_subset_Ioi_self)
  rw [sweepMeanTime_dominant ha, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_add hb (hc.div_const _),
    ← intervalIntegral.integral_sub (hb.add (hc.div_const _)) hr]
  simp only [intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  have hd : 0 < 1 - z / a := sub_pos.mpr ((div_lt_one ha).mpr hz.2)
  have h := hz.1.ne'
  have hq := (reflectedScale_pos ha).ne'
  unfold scaleRatioCorrection meanCorrection limitingMeanKernel
  field_simp [sub_ne_zero.mpr hz.2.ne']
  ring

private theorem integral_limitingMeanKernel_tail {a : ℝ} (ha : 0 < a) :
    0 ≤ a * (∫ z in Ioi a, limitingMeanKernel z) ∧
      a * (∫ z in Ioi a, limitingMeanKernel z) ≤ 2 := by
  refine ⟨mul_nonneg ha.le (setIntegral_nonneg measurableSet_Ioi
    (fun z hz => limitingMeanKernel_nonneg (ha.trans hz).le)), ?_⟩
  have hm : (fun z : ℝ => 2 * z ^ (-2 : ℝ)) =ᵐ[volume.restrict (Ioi a)]
      fun z => 2 / z ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, rpow_neg (ha.trans hz).le,
      rpow_two, div_eq_mul_inv]
  have hval : (∫ z in Ioi a, 2 / z ^ 2) = 2 / a := by
    rw [← integral_congr_ae hm, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha]
    norm_num [rpow_neg_one, div_eq_mul_inv]
  calc
    _ ≤ a * (∫ z in Ioi a, 2 / z ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ ha.le
      refine setIntegral_mono_on (integral_dawson_div.1.mono_set (Ioi_subset_Ioi ha.le))
        (((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha).const_mul 2).congr hm)
        measurableSet_Ioi fun z hz => limitingMeanKernel_le_inv_sq (ha.trans hz)
    _ = 2 := by rw [hval]; field_simp

private theorem intervalIntegrable_scaleRatioCorrection {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (scaleRatioCorrection a) volume 0 a := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le]
  have hS : Continuous (fun z => reflectedScale z / reflectedScale a) :=
    continuous_reflectedScale.div_const (reflectedScale a)
  have hc : ContinuousOn (scaleRatioCorrection a) (Ioo 0 a) := by
    unfold scaleRatioCorrection limitingMeanKernel
    exact ((continuous_dawson.const_mul 2).continuousOn.div (s := Ioo 0 a) continuousOn_id
      (fun z hz => hz.1.ne')).mul hS.continuousOn
  refine Integrable.of_bound (hc.aestronglyMeasurable measurableSet_Ioo) 2 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  have hr := reflectedScale_div_nonneg_and_le_one ha ⟨hz.1.le, hz.2.le⟩
  unfold scaleRatioCorrection
  rw [Real.norm_of_nonneg (mul_nonneg (limitingMeanKernel_nonneg hz.1.le) hr.1)]
  exact (mul_le_mul_of_nonneg_left hr.2 (limitingMeanKernel_nonneg hz.1.le)).trans
    (by simpa using limitingMeanKernel_le_two hz.1)

private theorem integral_scaleRatioCorrection_le {a : ℝ} (ha : 0 < a) :
    0 ≤ a * (∫ z in (0 : ℝ)..a, scaleRatioCorrection a z) ∧
      a * (∫ z in (0 : ℝ)..a, scaleRatioCorrection a z) ≤ 4 := by
  refine ⟨mul_nonneg ha.le (intervalIntegral_nonneg_Ioo ha.le fun z hz => ?_), ?_⟩
  · exact mul_nonneg (limitingMeanKernel_nonneg hz.1.le)
      (reflectedScale_div_nonneg_and_le_one ha ⟨hz.1.le, hz.2.le⟩).1
  let e : ℝ → ℝ := fun d => exp (-(a / 2) * d)
  have he : Continuous e := by fun_prop
  have hbound : (∫ d in (0 : ℝ)..a, e d) ≤ 2 / a := by
    rw [intervalIntegral.integral_of_le ha.le]
    have hint := integrableOn_exp_mul_Ioi (a := -(a / 2)) (by linarith) 0
    calc
      _ ≤ ∫ d in Ioi (0 : ℝ), e d :=
        setIntegral_mono_set (s := Ioc 0 a) hint
          (ae_of_all _ fun d => (exp_pos (-(a / 2) * d)).le)
          (ae_of_all _ fun _ hd => hd.1)
      _ = _ := by
        rw [show (∫ d in Ioi (0 : ℝ), e d) = _ from
          integral_exp_mul_Ioi (a := -(a / 2)) (by linarith) 0]
        simp
  have hs : (∫ z in (0 : ℝ)..a, e (a - z)) = ∫ d in (0 : ℝ)..a, e d := by
    rw [intervalIntegral.integral_comp_sub_left (f := e), sub_self, sub_zero]
  calc
    _ ≤ a * (∫ z in (0 : ℝ)..a, 2 * e (a - z)) := by
      apply mul_le_mul_of_nonneg_left _ ha.le
      apply intervalIntegral.integral_mono_on_of_le_Ioo ha.le
        (intervalIntegrable_scaleRatioCorrection ha)
        ((he.comp (continuous_const.sub continuous_id)).const_mul 2 |>.intervalIntegrable 0 a)
      intro z hz
      have hr := reflectedScale_div_le_exp ha ⟨hz.1.le, hz.2.le⟩
      have hv : exp (-(a * (a - z) / 2)) = e (a - z) := by dsimp [e]; congr 1; ring
      rw [hv] at hr
      exact (mul_le_mul_of_nonneg_right (limitingMeanKernel_le_two hz.1)
        (reflectedScale_div_nonneg_and_le_one ha ⟨hz.1.le, hz.2.le⟩).1).trans
        (mul_le_mul_of_nonneg_left hr zero_le_two)
    _ ≤ a * (2 * (2 / a)) := by
      rw [intervalIntegral.integral_const_mul, hs]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound zero_le_two) ha.le
    _ = 4 := by
      field_simp
      norm_num

private theorem tendsto_scaled_mean_sub :
    Tendsto (fun a : ℝ =>
      a * (a * sweepMeanTime (a ^ 2) 1 - π ^ ((3 : ℝ) / 2) / 2) / log a) atTop (𝓝 3) := by
  have h1 := tendsto_bounded_div_log
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ ha => integral_scaleRatioCorrection_le ha)
  have h2 := tendsto_bounded_div_log
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ ha => integral_limitingMeanKernel_tail ha)
  have h := (tendsto_meanCorrection.sub h1).sub h2
  simp only [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_mul_dawson_ge] with a ha hd
  have he := intervalIntegral.integral_Ioi_sub_Ioi integral_dawson_div.1 ha.le
  rw [integral_dawson_div.2] at he
  change π ^ ((3 : ℝ) / 2) / 2 - (∫ z in Ioi a, limitingMeanKernel z) =
    (∫ z in (0 : ℝ)..a, limitingMeanKernel z) at he
  rw [integral_meanKernel_split ha (intervalIntegrable_meanCorrection ha hd)
    (intervalIntegrable_scaleRatioCorrection ha), ← he]
  field_simp
  ring

/-- The logarithmic correction for the mean-time Green integral. -/
private theorem sweepMeanTime_dominant_isEquivalent :
    (fun α => sweepMeanTime α 1 - π ^ ((3 : ℝ) / 2) / (2 * √α)) ~[atTop]
      fun α => 3 * log α / (2 * α) := by
  have hs : Tendsto (√·) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b => ⟨b ^ 2, fun x hx => ?_⟩
    exact (le_abs_self b).trans (by rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt hx)
  apply isEquivalent_of_tendsto_one
  have h := (tendsto_scaled_mean_sub.comp hs).div_const 3
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
  have hα0 := zero_lt_one.trans hα
  have hlog := log_pos hα
  have hlog' : 0 < log (√α) := by rw [log_sqrt hα0.le]; positivity
  simp only [Pi.div_apply, sq_sqrt hα0.le, log_sqrt hα0.le]
  field_simp
  rw [sq_sqrt hα0.le]
  ring

private noncomputable def truncatedMeanKernel (a : ℝ) : ℝ → ℝ :=
  (Ioo 0 a).indicator (meanKernel a)

private noncomputable def positiveMeanKernel : ℝ → ℝ :=
  (Ioi 0).indicator limitingMeanKernel

private theorem meanKernel_eq {a z : ℝ} (hz : z ∈ Ioo 0 a) :
    meanKernel a z =
      limitingMeanKernel z + meanCorrection a z / a - scaleRatioCorrection a z := by
  have ha := hz.1.trans hz.2
  have hd : 0 < 1 - z / a := sub_pos.mpr ((div_lt_one ha).mpr hz.2)
  have hz0 := hz.1.ne'
  have hq := (reflectedScale_pos ha).ne'
  unfold meanKernel scaleRatioCorrection meanCorrection limitingMeanKernel
  field_simp [sub_ne_zero.mpr hz.2.ne']
  ring

private theorem integrable_positiveMeanKernel : Integrable positiveMeanKernel :=
  integral_dawson_div.1.integrable_indicator measurableSet_Ioi

private theorem integrable_truncatedMeanKernel {a : ℝ} (ha : 0 < a)
    (hd : 1 / 4 ≤ a * dawson a) : Integrable (truncatedMeanKernel a) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioo
  have hb := integral_dawson_div.1.mono_set (Ioo_subset_Ioi_self : Ioo 0 a ⊆ Ioi 0)
  have hc := (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).1
    (intervalIntegrable_meanCorrection ha hd)
  have hr := (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).1
    (intervalIntegrable_scaleRatioCorrection ha)
  refine ((hb.add (hc.div_const a)).sub hr).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  exact (meanKernel_eq hz).symm

private theorem truncatedMeanKernel_nonneg (a z : ℝ) : 0 ≤ truncatedMeanKernel a z := by
  unfold truncatedMeanKernel
  apply indicator_nonneg
  intro x hx
  have ha := hx.1.trans hx.2
  have hpos : 0 < 1 - x / a := sub_pos.mpr ((div_lt_one ha).mpr hx.2)
  exact mul_nonneg (div_nonneg (mul_nonneg zero_le_two (dawson_nonneg hx.1.le))
    (mul_nonneg hx.1.le hpos.le))
    (sub_nonneg.mpr (reflectedScale_div_nonneg_and_le_one ha ⟨hx.1.le, hx.2.le⟩).2)

private theorem positiveMeanKernel_nonneg (z : ℝ) : 0 ≤ positiveMeanKernel z :=
  indicator_nonneg (fun _ hz => limitingMeanKernel_nonneg (le_of_lt hz)) z

private theorem measurable_truncatedMeanKernel (a : ℝ) : Measurable (truncatedMeanKernel a) := by
  have hD := continuous_dawson.measurable
  have hS := continuous_reflectedScale.measurable
  unfold truncatedMeanKernel
  apply Measurable.indicator ?_ measurableSet_Ioo
  unfold meanKernel
  fun_prop

private theorem integral_truncatedMeanKernel {a : ℝ} (ha : 0 < a) :
    (∫ z, truncatedMeanKernel a z) = a * sweepMeanTime (a ^ 2) 1 := by
  rw [truncatedMeanKernel, integral_indicator measurableSet_Ioo, sweepMeanTime_dominant ha,
    intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo]
  rfl

private theorem tendsto_integral_truncatedMeanKernel :
    Tendsto (fun a : ℝ => ∫ z, truncatedMeanKernel a z) atTop
      (𝓝 (∫ z, positiveMeanKernel z)) := by
  have hl : Tendsto (fun a : ℝ => log a / a) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h := (tendsto_scaled_mean_sub.mul hl).const_add (π ^ ((3 : ℝ) / 2) / 2)
  simp only [mul_zero, add_zero] at h
  rw [positiveMeanKernel, integral_indicator measurableSet_Ioi]
  change Tendsto _ _ (𝓝 (∫ z in Ioi (0 : ℝ), 2 * dawson z / z))
  rw [integral_dawson_div.2]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with a ha
  have ha0 := zero_lt_one.trans ha
  have hlog := (log_pos ha).ne'
  rw [integral_truncatedMeanKernel ha0]
  field_simp
  ring

private theorem tendsto_truncatedMeanKernel (z : ℝ) :
    Tendsto (fun a => truncatedMeanKernel a z) atTop (𝓝 (positiveMeanKernel z)) := by
  by_cases hz : 0 < z
  · have hr := tendsto_reflectedScale_div_of_gap (z := fun _ => z)
      ((eventually_ge_atTop z).mono fun _ ha => ⟨hz.le, ha⟩)
      (tendsto_scaled_gap_atTop (tendsto_half_atTop.eventually (eventually_ge_atTop z)))
    have hq : Tendsto (fun a : ℝ => z / a) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have ht := ((tendsto_const_nhds (x := 2 * dawson z)).div
      (tendsto_const_nhds.mul ((tendsto_const_nhds (x := 1)).sub hq))
      (show z * (1 - 0) ≠ 0 by simpa using hz.ne')).mul
      ((tendsto_const_nhds (x := 1)).sub hr)
    simp only [sub_zero, mul_one] at ht
    simp only [positiveMeanKernel, indicator_of_mem (show z ∈ Ioi 0 from hz), limitingMeanKernel]
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop z] with a ha
    simp only [truncatedMeanKernel, indicator_of_mem (show z ∈ Ioo 0 a from ⟨hz, ha⟩),
      meanKernel, Pi.div_apply]
  · have h : ∀ a, truncatedMeanKernel a z = positiveMeanKernel z := fun a => by
      rw [truncatedMeanKernel, indicator_of_notMem (fun h : z ∈ Ioo 0 a => hz h.1),
        positiveMeanKernel, indicator_of_notMem hz]
    simpa only [h] using tendsto_const_nhds

private theorem measurable_positiveMeanKernel : Measurable positiveMeanKernel := by
  unfold positiveMeanKernel
  apply Measurable.indicator ?_ measurableSet_Ioi
  have h := continuous_dawson.measurable
  unfold limitingMeanKernel
  fun_prop

private theorem tendsto_integral_norm_truncatedMeanKernel_sub :
    Tendsto (fun a : ℝ => ∫ z, ‖truncatedMeanKernel a z - positiveMeanKernel z‖)
      atTop (𝓝 0) := by
  let m : ℝ → ℝ → ℝ := fun a z => min (truncatedMeanKernel a z) (positiveMeanKernel z)
  have hm (a : ℝ) : Measurable (m a) :=
    (measurable_truncatedMeanKernel a).min measurable_positiveMeanKernel
  have hb (a z : ℝ) : ‖m a z‖ ≤ positiveMeanKernel z := by
    rw [Real.norm_of_nonneg (le_min (truncatedMeanKernel_nonneg a z) (positiveMeanKernel_nonneg z))]
    exact min_le_right _ _
  have h := tendsto_integral_filter_of_dominated_convergence positiveMeanKernel
    (Eventually.of_forall fun a => (hm a).aestronglyMeasurable)
    (Eventually.of_forall fun a => ae_of_all _ (hb a)) integrable_positiveMeanKernel
    (ae_of_all _ fun z => by
      simpa only [min_self] using (tendsto_truncatedMeanKernel z).min tendsto_const_nhds)
  have hh := (tendsto_integral_truncatedMeanKernel.add
    (tendsto_const_nhds (x := ∫ z, positiveMeanKernel z))).sub (h.const_mul 2)
  simp only [min_self, ← two_mul, sub_self] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_mul_dawson_ge] with a ha hd
  have hK := integrable_truncatedMeanKernel ha hd
  have hMi : Integrable (m a) :=
    integrable_positiveMeanKernel.mono' (hm a).aestronglyMeasurable (ae_of_all _ (hb a))
  rw [← integral_const_mul, ← integral_add hK integrable_positiveMeanKernel]
  refine (integral_sub (hK.add integrable_positiveMeanKernel) (hMi.const_mul 2)).symm.trans ?_
  apply integral_congr_ae
  apply ae_of_all
  intro z
  simp only [Pi.add_apply, Real.norm_eq_abs, m]
  rcases le_total (truncatedMeanKernel a z) (positiveMeanKernel z) with hle | hle
  · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
    ring
  · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    ring

private theorem tendsto_integral_prod_mul_norm_sub :
    Tendsto (fun a : ℝ => ∫ p : ℝ × ℝ,
        ‖truncatedMeanKernel a p.1 * truncatedMeanKernel a p.2 -
          positiveMeanKernel p.1 * positiveMeanKernel p.2‖ ∂(volume.prod volume))
      atTop (𝓝 0) := by
  have h := tendsto_integral_norm_truncatedMeanKernel_sub.mul
    (tendsto_integral_truncatedMeanKernel.add
      (tendsto_const_nhds (x := ∫ z, positiveMeanKernel z)))
  rw [zero_mul] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_mul_dawson_ge] with a ha hd
  let d : ℝ → ℝ := fun z => ‖truncatedMeanKernel a z - positiveMeanKernel z‖
  have hk := integrable_truncatedMeanKernel ha hd
  have hb := integrable_positiveMeanKernel
  have hi : Integrable d := (hk.sub hb).norm
  calc
    _ ≤ ∫ p : ℝ × ℝ, d p.1 * truncatedMeanKernel a p.2 + positiveMeanKernel p.1 * d p.2
        ∂(volume.prod volume) := by
      have hprod := ((hk.mul_prod hk).sub (hb.mul_prod hb)).norm
      refine integral_mono hprod ((hi.mul_prod hk).add (hb.mul_prod hi)) fun p => ?_
      have he : truncatedMeanKernel a p.1 * truncatedMeanKernel a p.2 -
          positiveMeanKernel p.1 * positiveMeanKernel p.2 =
          (truncatedMeanKernel a p.1 - positiveMeanKernel p.1) * truncatedMeanKernel a p.2 +
            positiveMeanKernel p.1 * (truncatedMeanKernel a p.2 - positiveMeanKernel p.2) := by
        ring
      rw [he]
      simpa only [d, norm_mul, Real.norm_of_nonneg (truncatedMeanKernel_nonneg a p.2),
        Real.norm_of_nonneg (positiveMeanKernel_nonneg p.1)] using
          norm_add_le
            ((truncatedMeanKernel a p.1 - positiveMeanKernel p.1) * truncatedMeanKernel a p.2)
            (positiveMeanKernel p.1 * (truncatedMeanKernel a p.2 - positiveMeanKernel p.2))
    _ = _ := by
      rw [integral_add (hi.mul_prod hk) (hb.mul_prod hi), integral_prod_mul, integral_prod_mul]
      ring

private noncomputable def varianceFactor (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < a}.indicator
    (fun p => reflectedScale p.1 / reflectedScale p.2 *
      ((reflectedScale a - reflectedScale p.2) / (reflectedScale a - reflectedScale p.1))) p

private noncomputable def limitingVarianceFactor (p : ℝ × ℝ) : ℝ :=
  {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}.indicator
    (fun p => reflectedScale p.1 / reflectedScale p.2) p

private theorem measurable_varianceFactor (a : ℝ) : Measurable (varianceFactor a) := by
  have hf := continuous_reflectedScale.measurable
  unfold varianceFactor
  apply Measurable.indicator
  · fun_prop
  · exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))

private theorem measurable_limitingVarianceFactor : Measurable limitingVarianceFactor := by
  have hf := continuous_reflectedScale.measurable
  unfold limitingVarianceFactor
  apply Measurable.indicator
  · fun_prop
  · exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)

private theorem varianceFactor_mem_Icc (a : ℝ) (p : ℝ × ℝ) : varianceFactor a p ∈ Icc 0 1 := by
  by_cases h : 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < a
  · rw [varianceFactor, indicator_of_mem h]
    have hr := reflectedScale_div_nonneg_and_le_one (h.1.trans h.2.1) ⟨h.1.le, h.2.1.le⟩
    have ha := strictMono_reflectedScale h.2.2
    have hu := strictMono_reflectedScale (h.2.1.trans h.2.2)
    have huz := strictMono_reflectedScale h.2.1
    have h0 := div_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hu.le)
    have h1 := (div_le_one (sub_pos.mpr hu)).mpr (sub_le_sub_left huz.le _)
    exact ⟨mul_nonneg hr.1 h0, (mul_le_of_le_one_right hr.1 h1).trans hr.2⟩
  · rw [varianceFactor, indicator_of_notMem h]
    exact ⟨le_rfl, zero_le_one⟩

private theorem limitingVarianceFactor_mem_Icc (p : ℝ × ℝ) :
    limitingVarianceFactor p ∈ Icc 0 1 := by
  by_cases h : 0 < p.1 ∧ p.1 < p.2
  · rw [limitingVarianceFactor, indicator_of_mem h]
    exact reflectedScale_div_nonneg_and_le_one (h.1.trans h.2) ⟨h.1.le, h.2.le⟩
  · rw [limitingVarianceFactor, indicator_of_notMem h]
    exact ⟨le_rfl, zero_le_one⟩

private theorem tendsto_scaleRatio_const {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun a => reflectedScale z / reflectedScale a) atTop (𝓝 0) :=
  tendsto_reflectedScale_div_of_gap (z := fun _ => z)
    ((eventually_ge_atTop z).mono fun _ ha => ⟨hz, ha⟩)
    (tendsto_scaled_gap_atTop (tendsto_half_atTop.eventually (eventually_ge_atTop z)))

private theorem tendsto_varianceFactor (p : ℝ × ℝ) :
    Tendsto (fun a => varianceFactor a p) atTop (𝓝 (limitingVarianceFactor p)) := by
  by_cases h : 0 < p.1 ∧ p.1 < p.2
  · rw [limitingVarianceFactor, indicator_of_mem h]
    have hu := (tendsto_const_nhds (x := 1)).sub (tendsto_scaleRatio_const h.1.le)
    have hz := (tendsto_const_nhds (x := 1)).sub (tendsto_scaleRatio_const (h.1.trans h.2).le)
    have hf := (hz.div hu (by norm_num)).const_mul (reflectedScale p.1 / reflectedScale p.2)
    simp only [sub_zero, div_one, mul_one] at hf
    refine hf.congr' ?_
    filter_upwards [eventually_gt_atTop p.2] with a ha
    have h0 := (reflectedScale_pos (h.1.trans (h.2.trans ha))).ne'
    rw [varianceFactor, indicator_of_mem (show 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < a from
      ⟨h.1, h.2, ha⟩)]
    simp only [Pi.div_apply]
    rw [one_sub_div h0, one_sub_div h0, div_div_div_cancel_right₀ h0]
  · have he (a : ℝ) : varianceFactor a p = limitingVarianceFactor p := by
      rw [varianceFactor, indicator_of_notMem
        (fun h' : 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < a => h ⟨h'.1, h'.2.1⟩),
        limitingVarianceFactor, indicator_of_notMem h]
    simpa only [he] using tendsto_const_nhds

private noncomputable def varianceIntegrand (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  truncatedMeanKernel a p.1 * truncatedMeanKernel a p.2 * varianceFactor a p

private noncomputable def limitingVarianceIntegrand (p : ℝ × ℝ) : ℝ :=
  positiveMeanKernel p.1 * positiveMeanKernel p.2 * limitingVarianceFactor p

private theorem integrable_mul_factor {k : ℝ → ℝ} (hk : Integrable k)
    (hn : ∀ z, 0 ≤ k z) {r : ℝ × ℝ → ℝ} (hr : Measurable r) (hb : ∀ p, r p ∈ Icc 0 1) :
    Integrable (fun p : ℝ × ℝ => k p.1 * k p.2 * r p) (volume.prod volume) := by
  apply (hk.mul_prod hk).mono' ((hk.mul_prod hk).aestronglyMeasurable.mul hr.aestronglyMeasurable)
  exact ae_of_all _ fun p => by
    change ‖k p.1 * k p.2 * r p‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hn p.1) (hn p.2)) (hb p).1)]
    exact mul_le_of_le_one_right (mul_nonneg (hn p.1) (hn p.2)) (hb p).2

private theorem tendsto_integral_varianceIntegrand :
    Tendsto (fun a => ∫ p, varianceIntegrand a p ∂(volume.prod volume)) atTop
      (𝓝 (∫ p, limitingVarianceIntegrand p ∂(volume.prod volume))) := by
  let ν : Measure (ℝ × ℝ) := volume.prod volume
  let f : ℝ → ℝ × ℝ → ℝ := fun a p =>
    positiveMeanKernel p.1 * positiveMeanKernel p.2 * varianceFactor a p
  have hk := integrable_positiveMeanKernel
  have hbase := hk.mul_prod hk
  have hf (a : ℝ) : Integrable (f a) ν :=
    integrable_mul_factor hk positiveMeanKernel_nonneg
      (measurable_varianceFactor a) (varianceFactor_mem_Icc a)
  have h := tendsto_integral_filter_of_dominated_convergence
    (fun p => positiveMeanKernel p.1 * positiveMeanKernel p.2)
    (Eventually.of_forall fun a => (hf a).aestronglyMeasurable)
    (Eventually.of_forall fun a => ae_of_all ν fun p => by
      have hn := mul_nonneg (positiveMeanKernel_nonneg p.1) (positiveMeanKernel_nonneg p.2)
      rw [Real.norm_of_nonneg (mul_nonneg hn (varianceFactor_mem_Icc a p).1)]
      exact mul_le_of_le_one_right hn (varianceFactor_mem_Icc a p).2)
    hbase (ae_of_all ν fun p => (tendsto_varianceFactor p).const_mul _)
  have hdiff : Tendsto (fun a => (∫ p, varianceIntegrand a p ∂ν) - ∫ p, f a p ∂ν) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_integral_prod_mul_norm_sub
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_mul_dawson_ge] with a ha hd
    have hK := integrable_truncatedMeanKernel ha hd
    have hV : Integrable (varianceIntegrand a) ν :=
      integrable_mul_factor hK (truncatedMeanKernel_nonneg a)
        (measurable_varianceFactor a) (varianceFactor_mem_Icc a)
    rw [← integral_sub hV (hf a)]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono (hV.sub (hf a)).norm
      (((hK.mul_prod hK).sub hbase).norm) fun p => ?_
    change ‖truncatedMeanKernel a p.1 * truncatedMeanKernel a p.2 * varianceFactor a p -
      positiveMeanKernel p.1 * positiveMeanKernel p.2 * varianceFactor a p‖ ≤ _
    rw [← sub_mul, norm_mul, Real.norm_of_nonneg (varianceFactor_mem_Icc a p).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (varianceFactor_mem_Icc a p).2
  have ht := (h.add hdiff).congr (fun a => by
    change (∫ p, f a p ∂ν) + ((∫ p, varianceIntegrand a p ∂ν) - ∫ p, f a p ∂ν) =
      ∫ p, varianceIntegrand a p ∂ν
    ring)
  simpa only [add_zero, limitingVarianceIntegrand, ν] using ht

private theorem integral_limitingVarianceIntegrand_pos :
    0 < ∫ p, limitingVarianceIntegrand p ∂(volume.prod volume) := by
  have hi : Integrable limitingVarianceIntegrand (volume.prod volume) :=
    integrable_mul_factor integrable_positiveMeanKernel positiveMeanKernel_nonneg
      measurable_limitingVarianceFactor limitingVarianceFactor_mem_Icc
  have hn : ∀ p, 0 ≤ limitingVarianceIntegrand p := fun p => mul_nonneg
    (mul_nonneg (positiveMeanKernel_nonneg p.1) (positiveMeanKernel_nonneg p.2))
    (limitingVarianceFactor_mem_Icc p).1
  rw [integral_pos_iff_support_of_nonneg hn hi]
  have hs : Ioo (1 : ℝ) 2 ×ˢ Ioo (2 : ℝ) 3 ⊆ Function.support limitingVarianceIntegrand := by
    rintro ⟨u, z⟩ ⟨hu, hz⟩
    have hu0 := zero_lt_one.trans hu.1
    have hz0 := (by norm_num : (0 : ℝ) < 2).trans hz.1
    have huv := hu.2.trans hz.1
    apply ne_of_gt
    unfold limitingVarianceIntegrand positiveMeanKernel limitingVarianceFactor
    have hF : (u, z) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := ⟨hu0, huv⟩
    rw [indicator_of_mem (show u ∈ Ioi 0 from hu0),
      indicator_of_mem (show z ∈ Ioi 0 from hz0), indicator_of_mem hF]
    have hD (x : ℝ) (hx : 0 < x) : 0 < dawson x :=
      div_pos (reflectedScale_pos hx) (exp_pos _)
    unfold limitingMeanKernel
    exact mul_pos (mul_pos (div_pos (mul_pos zero_lt_two (hD u hu0)) hu0)
      (div_pos (mul_pos zero_lt_two (hD z hz0)) hz0))
      (div_pos (reflectedScale_pos hu0) (reflectedScale_pos hz0))
  apply lt_of_lt_of_le ?_ (measure_mono hs)
  rw [Measure.prod_prod]
  norm_num

private theorem integral_varianceIntegrand_slice {a u : ℝ} (hu : u ∈ Ioo 0 a) :
    (∫ z, varianceIntegrand a (u, z)) =
      ∫ z in u..a, sweepGreen (a ^ 2) 1 0 (1 - u / a) *
        sweepGreen (a ^ 2) 1 (1 - u / a) (1 - z / a) := by
  rw [intervalIntegral.integral_of_le hu.2.le, integral_Ioc_eq_integral_Ioo]
  rw [← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  by_cases hz : z ∈ Ioo u a
  · have hz0 : z ∈ Ioo 0 a := ⟨hu.1.trans hz.1, hz.2⟩
    have hF : (u, z) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < a} :=
      ⟨hu.1, hz.1, hz.2⟩
    simp only [varianceIntegrand, truncatedMeanKernel, varianceFactor, hu, hz0, hz, hF,
      indicator_of_mem]
    rw [sweepGreen_dominant_of_lt hu.1 hz.1 hz.2, sweepGreen_dominant_zero hu,
      sweepGreen_dominant_zero hz0]
    unfold meanKernel
    ring
  · have he : (u, z) ∉ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < a} :=
      fun h => hz ⟨h.2.1, h.2.2⟩
    simp only [varianceIntegrand, varianceFactor, indicator_of_notMem he, mul_zero,
      indicator_of_notMem hz]

private theorem varianceIntegrand_zero_of_notMem {a u : ℝ} (hu : u ∉ Ioo 0 a) (z : ℝ) :
    varianceIntegrand a (u, z) = 0 := by
  simp [varianceIntegrand, truncatedMeanKernel, hu]

private theorem sweepTimeVariance_dominant_scaled {a : ℝ} (ha : 0 < a)
    (hd : 1 / 4 ≤ a * dawson a) :
    a ^ 2 * sweepTimeVariance (a ^ 2) 1 = 2 * ∫ p, varianceIntegrand a p ∂(volume.prod volume) := by
  let g := sweepGreen (a ^ 2) 1
  let f : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, g 0 x * g x y
  have hi : Integrable (varianceIntegrand a) (volume.prod volume) :=
    integrable_mul_factor (integrable_truncatedMeanKernel ha hd) (truncatedMeanKernel_nonneg a)
      (measurable_varianceFactor a) (varianceFactor_mem_Icc a)
  rw [integral_prod _ hi]
  have hout : (∫ u in (0 : ℝ)..a, f (1 - u / a)) = a * ∫ x in (0 : ℝ)..1, f x := by
    simpa only [div_self ha.ne', zero_div, sub_zero, sub_self, smul_eq_mul] using
      intervalIntegral.integral_comp_sub_div f (a := 0) (b := a) ha.ne' 1
  have heq : (∫ u in (0 : ℝ)..a, f (1 - u / a)) = (∫ u, ∫ z, varianceIntegrand a (u, z)) / a := by
    rw [← integral_div, intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    apply ae_of_all
    intro u
    by_cases hu : u ∈ Ioo 0 a
    · rw [indicator_of_mem hu]
      change f (1 - u / a) = (∫ z, varianceIntegrand a (u, z)) / a
      rw [integral_varianceIntegrand_slice hu]
      have hin := intervalIntegral.integral_comp_sub_div
        (fun y => g 0 (1 - u / a) * g (1 - u / a) y) (a := u) (b := a) ha.ne' 1
      simp only [div_self ha.ne', sub_self, smul_eq_mul] at hin
      rw [hin]
      change f (1 - u / a) = a * f (1 - u / a) / a
      field_simp
    · simp [indicator_of_notMem hu, varianceIntegrand_zero_of_notMem hu]
  have h := hout.symm.trans heq
  change a ^ 2 * (2 * ∫ x in (0 : ℝ)..1, f x) = _
  calc
    _ = 2 * a * (a * ∫ x in (0 : ℝ)..1, f x) := by ring
    _ = _ := by rw [h]; field_simp

private theorem tendsto_scaled_sweepTimeVariance :
    Tendsto (fun a : ℝ => a ^ 2 * sweepTimeVariance (a ^ 2) 1) atTop
      (𝓝 (2 * ∫ p, limitingVarianceIntegrand p ∂(volume.prod volume))) := by
  refine (tendsto_integral_varianceIntegrand.const_mul 2).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_mul_dawson_ge] with a ha hd
  exact (sweepTimeVariance_dominant_scaled ha hd).symm

/-- The inverse-selection asymptotic for the variance Green integral. -/
private theorem sweepTimeVariance_dominant_isEquivalent :
    ∃ c : ℝ, 0 < c ∧ (fun α => sweepTimeVariance α 1) ~[atTop] fun α => c / α := by
  let c : ℝ := 2 * ∫ p, limitingVarianceIntegrand p ∂(volume.prod volume)
  have hc : 0 < c := mul_pos zero_lt_two integral_limitingVarianceIntegrand_pos
  refine ⟨c, hc, isEquivalent_of_tendsto_one ?_⟩
  have hs : Tendsto (√·) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b => ⟨b ^ 2, fun x hx => ?_⟩
    exact (le_abs_self b).trans (by rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt hx)
  have h := (tendsto_scaled_sweepTimeVariance.comp hs).div_const c
  change Tendsto _ _ (𝓝 (c / c)) at h
  rw [div_self hc.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  simp only [Pi.div_apply, Function.comp_apply, sq_sqrt hα.le]
  field_simp

/-! ### Smooth solutions of the conditioned backward equation -/

private theorem contDiff_unitIntervalIntegral {n : ℕ∞} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ n f.uncurry) :
    ContDiff ℝ n (fun x => ∫ t in (0 : ℝ)..1, f x t) := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact hf.parametric_integral (k := Icc (0 : ℝ) 1) isCompact_Icc Ioc_subset_Icc_self (by simp)

/-- The continuous extension of `sweepScale α 1 x / x` at zero. -/
private noncomputable def scaleAverage (α x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, sweepScaleDensity α 1 (x * t)

private theorem contDiff_sweepScaleDensity_dominant (α : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (sweepScaleDensity α 1) := by
  unfold sweepScaleDensity
  fun_prop

private theorem contDiff_scaleAverage (α : ℝ) {n : ℕ∞} : ContDiff ℝ n (scaleAverage α) := by
  apply contDiff_unitIntervalIntegral
  change ContDiff ℝ n (fun p : ℝ × ℝ => sweepScaleDensity α 1 (p.1 * p.2))
  exact (contDiff_sweepScaleDensity_dominant α).comp (by fun_prop)

private theorem scaleAverage_pos (α x : ℝ) : 0 < scaleAverage α x := by
  apply intervalIntegral.integral_pos (by norm_num)
  · exact ((continuous_sweepScaleDensity α 1).comp
      (continuous_const.mul continuous_id)).continuousOn
  · exact fun t _ => (exp_pos _).le
  · exact ⟨0, left_mem_Icc.mpr zero_le_one, exp_pos _⟩

private theorem scaleAverage_zero (α : ℝ) : scaleAverage α 0 = 1 := by
  simp [scaleAverage, sweepScaleDensity]

private theorem sweepScale_eq_mul_scaleAverage (α x : ℝ) :
    sweepScale α 1 x = x * scaleAverage α x := by
  unfold sweepScale scaleAverage
  simpa only [smul_eq_mul, mul_zero, mul_one] using
    (intervalIntegral.smul_integral_comp_mul_left (sweepScaleDensity α 1) (a := 0) (b := 1) x).symm

private noncomputable def poissonWeight (α : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  scaleAverage α y ^ 2 * f y / sweepScaleDensity α 1 y

private theorem contDiff_poissonWeight {α : ℝ} {f : ℝ → ℝ} {n : ℕ∞} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (poissonWeight α f) :=
  (((contDiff_scaleAverage α).pow 2).mul hf).div (contDiff_sweepScaleDensity_dominant α)
    (fun _ => (exp_pos _).ne')

/-- The negative derivative of the potential, written using a fixed interval of integration. -/
private noncomputable def poissonSlope (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (2 * sweepScaleDensity α 1 x) * (∫ t in (0 : ℝ)..1, t * poissonWeight α f (x * t)) /
    scaleAverage α x ^ 2

private noncomputable def poissonPotential (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in x..1, poissonSlope α f y

private theorem contDiff_poissonSlope {α : ℝ} {f : ℝ → ℝ} {n : ℕ∞} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (poissonSlope α f) := by
  have hi : ContDiff ℝ n (fun x => ∫ t in (0 : ℝ)..1, t * poissonWeight α f (x * t)) := by
    apply contDiff_unitIntervalIntegral
    change ContDiff ℝ n (fun p : ℝ × ℝ => p.2 * poissonWeight α f (p.1 * p.2))
    exact contDiff_snd.mul ((contDiff_poissonWeight hf).comp (by fun_prop))
  have hd : ContDiff ℝ n (fun x => 2 * sweepScaleDensity α 1 x) :=
    contDiff_const.mul (contDiff_sweepScaleDensity_dominant α)
  exact (hd.mul hi).div
    ((contDiff_scaleAverage α).pow 2) (fun x => pow_ne_zero _ (scaleAverage_pos α x).ne')

private theorem hasDerivAt_poissonPotential {α : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x : ℝ) :
    HasDerivAt (poissonPotential α f) (-poissonSlope α f x) x := by
  have hc := (contDiff_poissonSlope (α := α) hf).continuous
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable x 1)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem contDiff_poissonPotential {α : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 2 (poissonPotential α f) := by
  have h (x : ℝ) := hasDerivAt_poissonPotential (α := α) hf x
  change ContDiff ℝ (1 + 1) (poissonPotential α f)
  refine contDiff_succ_iff_deriv.mpr ⟨fun x => (h x).differentiableAt, by simp, ?_⟩
  have he : deriv (poissonPotential α f) = fun x => -poissonSlope α f x :=
    funext fun x => (h x).deriv
  rw [he]
  exact (contDiff_poissonSlope hf).neg

private theorem poissonSlope_zero (α : ℝ) (f : ℝ → ℝ) : poissonSlope α f 0 = f 0 := by
  unfold poissonSlope poissonWeight
  simp only [zero_mul, scaleAverage_zero, sweepScaleDensity, mul_zero, one_pow, one_mul, div_one]
  rw [intervalIntegral.integral_mul_const, integral_id]
  norm_num
  ring

private theorem poissonSlope_eq {α : ℝ} (f : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    poissonSlope α f x =
      2 * sweepScaleDensity α 1 x * (∫ y in (0 : ℝ)..x, y * poissonWeight α f y) /
        sweepScale α 1 x ^ 2 := by
  have h := intervalIntegral.smul_integral_comp_mul_left
    (fun y => y * poissonWeight α f y) (a := 0) (b := 1) x
  simp only [smul_eq_mul, mul_zero, mul_one] at h
  rw [← h, sweepScale_eq_mul_scaleAverage, poissonSlope]
  have he : (∫ y in (0 : ℝ)..1, x * y * poissonWeight α f (x * y)) =
      x * ∫ t in (0 : ℝ)..1, t * poissonWeight α f (x * t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [he]
  field_simp [(scaleAverage_pos α x).ne']
  simp only [mul_comm x]

private theorem hasDerivAt_sweepScaleDensity_dominant (α x : ℝ) :
    HasDerivAt (sweepScaleDensity α 1) (-2 * α * (1 - x) * sweepScaleDensity α 1 x) x := by
  have he : sweepScaleDensity α 1 = fun y => exp (-(α * (2 * y - y ^ 2))) := by
    funext y
    unfold sweepScaleDensity
    congr 1
    ring
  have hp : HasDerivAt (fun y => -(α * (2 * y - y ^ 2))) (-2 * α * (1 - x)) x := by
    convert ((((hasDerivAt_id x).const_mul 2).fun_sub ((hasDerivAt_id x).pow 2)).const_mul α).neg
      using 1
    · rfl
    · change _ = -(α * (2 * 1 - 2 * x ^ 1 * 1))
      ring
  rw [he]
  convert hp.exp using 1
  ring

/-- For a smooth cost with the factor `1 - x`, the potential solves the generator equation
including the entrance boundary at zero. -/
private theorem diffusionGenerator_poissonPotential {α : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (x : ℝ) :
    diffusionGenerator (conditionedSweepDrift α 1) (fun y => y * (1 - y))
      (poissonPotential α f) x = -(1 - x) * f x := by
  have hd : deriv (poissonPotential α f) = fun y => -poissonSlope α f y :=
    funext fun y => (hasDerivAt_poissonPotential hf y).deriv
  rw [diffusionGenerator, hd]
  by_cases hx : x = 0
  · subst x
    simp [conditionedSweepDrift, poissonSlope_zero]
  have hR := hasDerivAt_sweepScaleDensity_dominant α x
  have hS : HasDerivAt (sweepScale α 1) (sweepScaleDensity α 1 x) x :=
    ((continuous_sweepScaleDensity α 1).integral_hasStrictDerivAt 0 x).hasDerivAt
  have hS0 : sweepScale α 1 x ≠ 0 := by
    rw [sweepScale_eq_mul_scaleAverage]
    exact mul_ne_zero hx (scaleAverage_pos α x).ne'
  have hc : Continuous (fun y => y * poissonWeight α f y) :=
    continuous_id.mul (contDiff_poissonWeight hf).continuous
  have hJ := (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hAlt := (((hR.const_mul 2).fun_mul hJ).fun_div (hS.pow 2) (pow_ne_zero _ hS0)).neg
  have hev : (fun y => -(2 * sweepScaleDensity α 1 y *
      (∫ t in (0 : ℝ)..y, t * poissonWeight α f t) / sweepScale α 1 y ^ 2)) =ᶠ[𝓝 x]
      fun y => -poissonSlope α f y := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [poissonSlope_eq f hy]
  rw [(hAlt.congr_of_eventuallyEq hev.symm).deriv]
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [poissonSlope_eq f hx, conditionedSweepDrift, ite_eq_right hx, sweepDrift,
    poissonWeight, sweepScale_eq_mul_scaleAverage α x]
  have hr0 : sweepScaleDensity α 1 x ≠ 0 := (exp_pos _).ne'
  field_simp [(scaleAverage_pos α x).ne']
  ring

private theorem integral_sweepScaleDensity_div_sq (α : ℝ) {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    (∫ t in a..1, sweepScaleDensity α 1 t / sweepScale α 1 t ^ 2) =
      (sweepScale α 1 a)⁻¹ - (sweepScale α 1 1)⁻¹ := by
  have hS (t : ℝ) : HasDerivAt (sweepScale α 1) (sweepScaleDensity α 1 t) t :=
    ((continuous_sweepScaleDensity α 1).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hne (t : ℝ) (ht : t ∈ uIcc a 1) : sweepScale α 1 t ≠ 0 := by
    rw [uIcc_of_le ha.2] at ht
    exact (sweepScale_pos α 1 (ha.1.trans_le ht.1)).ne'
  have hder (t : ℝ) (ht : t ∈ uIcc a 1) :
      HasDerivAt (fun y => -(sweepScale α 1 y)⁻¹)
        (sweepScaleDensity α 1 t / sweepScale α 1 t ^ 2) t := by
    change HasDerivAt (-(sweepScale α 1)⁻¹) _ t
    simpa only [neg_div, neg_neg] using ((hS t).inv (hne t ht)).neg
  have hc : ContinuousOn (fun t => sweepScaleDensity α 1 t / sweepScale α 1 t ^ 2) (uIcc a 1) :=
    (continuous_sweepScaleDensity α 1).continuousOn.div
      ((continuous_iff_continuousAt.2 (fun t => (hS t).continuousAt)).pow 2).continuousOn
      (fun t ht => pow_ne_zero _ (hne t ht))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hc.intervalIntegrable]
  ring

private theorem sweepGreen_mul_cost_eq {α x y : ℝ} {f : ℝ → ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    sweepGreen α 1 x y * ((1 - y) * f y) =
      2 * (y * poissonWeight α f y) *
        ((sweepScale α 1 (max x y))⁻¹ - (sweepScale α 1 1)⁻¹) := by
  have hyS := (sweepScale_pos α 1 hy.1).ne'
  have h1S := (sweepScale_pos α 1 one_pos).ne'
  have hR : sweepScaleDensity α 1 y ≠ 0 := (exp_pos _).ne'
  have hy1 : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
  by_cases hxy : x ≤ y
  · rw [max_eq_right hxy, sweepGreen, ite_eq_left hxy, poissonWeight]
    rw [sweepScale_eq_mul_scaleAverage α y] at hyS ⊢
    field_simp [hy.1.ne', hy1, h1S, hR, (scaleAverage_pos α y).ne']
  · have hxS := (sweepScale_pos α 1 (hy.1.trans (lt_of_not_ge hxy))).ne'
    rw [max_eq_left (le_of_not_ge hxy), sweepGreen, ite_eq_right hxy, poissonWeight,
      sweepScale_eq_mul_scaleAverage α y]
    field_simp [hy.1.ne', hy1, h1S, hR, hxS]

private theorem continuous_sweepScale_dominant (α : ℝ) : Continuous (sweepScale α 1) :=
  continuous_iff_continuousAt.2 fun t =>
    ((continuous_sweepScaleDensity α 1).integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt

private theorem poissonPotential_eq_integral {α x : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hf0 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ f y)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    poissonPotential α f x =
      ∫ y in Ioo (0 : ℝ) 1, sweepGreen α 1 x y * ((1 - y) * f y) := by
  let g : ℝ → ℝ := fun y => y * poissonWeight α f y
  let k : ℝ → ℝ := fun t => 2 * sweepScaleDensity α 1 t / sweepScale α 1 t ^ 2
  let K : ℝ → ℝ → ℝ := fun t y => k t * (Iio t).indicator g y
  let μ := volume.restrict (Ioo x 1)
  let ν := volume.restrict (Ioo (0 : ℝ) 1)
  have hg : Continuous g := continuous_id.mul (contDiff_poissonWeight hf).continuous
  have hg0 (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : 0 ≤ g y := by
    dsimp only [g, poissonWeight]
    exact mul_nonneg hy.1.le (div_nonneg (mul_nonneg (sq_nonneg _) (hf0 y ⟨hy.1.le, hy.2.le⟩))
      (exp_pos _).le)
  have hk0 (t : ℝ) : 0 ≤ k t :=
    div_nonneg (mul_nonneg zero_le_two (exp_pos _).le) (sq_nonneg _)
  have hk : Measurable k := (measurable_const.mul (continuous_sweepScaleDensity α 1).measurable).div
    ((continuous_sweepScale_dominant α).measurable.pow_const 2)
  have hmeas : Measurable (Function.uncurry K) := by
    have he : Function.uncurry K = fun p : ℝ × ℝ =>
        k p.1 * {p : ℝ × ℝ | p.2 < p.1}.indicator (fun q => g q.2) p := by
      funext p
      by_cases hp : p.2 < p.1 <;> simp [K, Function.uncurry, hp, Set.indicator]
    rw [he]
    exact (hk.comp measurable_fst).mul
      ((hg.measurable.comp measurable_snd).indicator
        (measurableSet_lt measurable_snd measurable_fst))
  have hleft (t : ℝ) (ht : t ∈ Ioo x 1) :
      (∫ y, K t y ∂ν) = poissonSlope α f t := by
    have ht0 := hx.1.trans_lt ht.1
    change (∫ y in Ioo (0 : ℝ) 1, k t * (Iio t).indicator g y) = _
    have he : Ioo (0 : ℝ) 1 ∩ Iio t = Ioo (0 : ℝ) t := by
      ext y
      simp only [mem_inter_iff, mem_Ioo, mem_Iio]
      grind
    rw [integral_const_mul, setIntegral_indicator measurableSet_Iio, he,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht0.le,
      poissonSlope_eq f ht0.ne']
    change ((2 * sweepScaleDensity α 1 t) / sweepScale α 1 t ^ 2) *
      (∫ y in (0 : ℝ)..t, g y) = _
    ring
  have hprod : Integrable (Function.uncurry K) (μ.prod ν) := by
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact ae_of_all _ fun t => (((hg.integrableOn_Icc (a := 0) (b := 1)).mono_set
        Ioo_subset_Icc_self).indicator measurableSet_Iio).const_mul (k t)
    · have hi : IntegrableOn (poissonSlope α f) (Icc x 1) :=
        (contDiff_poissonSlope hf).continuous.integrableOn_Icc
      refine (hi.mono_set Ioo_subset_Icc_self).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [← hleft t ht]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hn : 0 ≤ K t y := by
        change 0 ≤ k t * (Iio t).indicator g y
        by_cases hyt : y ∈ Iio t
        · rw [indicator_of_mem hyt]
          exact mul_nonneg (hk0 t) (hg0 y hy)
        · simp [indicator_of_notMem hyt]
      exact (Real.norm_of_nonneg hn).symm
  have hright (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      (∫ t, K t y ∂μ) = sweepGreen α 1 x y * ((1 - y) * f y) := by
    have hM : max x y ∈ Ioc (0 : ℝ) 1 := ⟨hy.1.trans_le (le_max_right _ _), max_le hx.2 hy.2.le⟩
    have he : Ioo x 1 ∩ Ioi y = Ioo (max x y) 1 := by
      ext t
      simp only [mem_inter_iff, mem_Ioo, mem_Ioi, max_lt_iff]
      tauto
    have heq (t : ℝ) :
        K t y = (Ioi y).indicator (fun s => k s * g y) t := by
      by_cases ht : y < t <;> simp [K, Set.indicator, ht]
    simp_rw [heq]
    change (∫ t in Ioo x 1, (Ioi y).indicator (fun s => k s * g y) t) = _
    rw [setIntegral_indicator measurableSet_Ioi, he, integral_mul_const,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hM.2,
      sweepGreen_mul_cost_eq hy]
    have hk' : k = fun t => 2 * (sweepScaleDensity α 1 t / sweepScale α 1 t ^ 2) :=
      funext fun t => mul_div_assoc _ _ _
    rw [hk', intervalIntegral.integral_const_mul, integral_sweepScaleDensity_div_sq α hM]
    ring
  calc
    poissonPotential α f x = ∫ t, ∫ y, K t y ∂ν ∂μ := by
      rw [poissonPotential, intervalIntegral.integral_of_le hx.2, integral_Ioc_eq_integral_Ioo]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (hleft t ht).symm
    _ = ∫ y, ∫ t, K t y ∂μ ∂ν := integral_integral_swap hprod
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact hright y hy

private theorem measurable_sweepGreen_dominant (α : ℝ) :
    Measurable (fun p : ℝ × ℝ => sweepGreen α 1 p.1 p.2) := by
  have hS := (continuous_sweepScale_dominant α).measurable
  have hR := (continuous_sweepScaleDensity α 1).measurable
  have hL : Measurable (Prod.fst : ℝ × ℝ → ℝ) := measurable_fst
  have hT : Measurable (Prod.snd : ℝ × ℝ → ℝ) := measurable_snd
  have hA := hS.comp hL
  have hB := hS.comp hT
  have hD := ((measurable_const.mul (hT.mul (measurable_const.sub hT))).mul (hR.comp hT) :
    Measurable (fun p : ℝ × ℝ => sweepScale α 1 1 * (p.2 * (1 - p.2)) *
      sweepScaleDensity α 1 p.2))
  exact Measurable.ite (measurableSet_le hL hT)
    (((measurable_const.mul (measurable_const.sub hB)).mul hB).div hD)
    (((measurable_const.mul (measurable_const.sub hA)).mul (hB.pow_const 2)).div (hD.mul hA))

private theorem sweepGreen_le_atZero {α x y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) : sweepGreen α 1 x y ≤ sweepGreen α 1 0 y := by
  have h := sweepGreen_mul_cost_eq (α := α) (x := x) (f := fun _ => 1) hy
  have h0 := sweepGreen_mul_cost_eq (α := α) (x := 0) (f := fun _ => 1) hy
  simp only [mul_one, max_eq_right hy.1.le] at h h0
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hy.2)
  rw [h, h0]
  have hW : 0 ≤ poissonWeight α (fun _ => 1) y :=
    div_nonneg (mul_nonneg (sq_nonneg _) zero_le_one) (exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg zero_le_two (mul_nonneg hy.1.le hW))
  exact sub_le_sub_right
    (inv_anti₀ (sweepScale_pos α 1 hy.1) (sweepScale_mono α 1 (le_max_right x y))) _

private theorem exists_continuous_sweepGreen_atZero (α : ℝ) :
    ∃ K : ℝ → ℝ, Continuous K ∧ EqOn K (sweepGreen α 1 0) (Ioo (0 : ℝ) 1) := by
  let r := sweepScaleDensity α 1
  let tail : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..1, r (y + (1 - y) * t)
  have ht : Continuous tail := by
    apply ContDiff.continuous (𝕜 := ℝ) (n := 0)
    apply contDiff_unitIntervalIntegral
    change ContDiff ℝ 0 (fun p : ℝ × ℝ => r (p.1 + (1 - p.1) * p.2))
    exact (contDiff_sweepScaleDensity_dominant α).comp (by fun_prop)
  let K : ℝ → ℝ := fun y => 2 * tail y * scaleAverage α y / (sweepScale α 1 1 * r y)
  have hK : Continuous K :=
    ((continuous_const.mul ht).mul (contDiff_scaleAverage (n := 0) α).continuous).div
      (continuous_const.mul (continuous_sweepScaleDensity α 1))
      (fun y => mul_ne_zero (sweepScale_pos α 1 one_pos).ne' (exp_pos _).ne')
  refine ⟨K, hK, ?_⟩
  intro y hy
  have hs : sweepScale α 1 1 - sweepScale α 1 y = (1 - y) * tail y := by
    unfold sweepScale
    rw [intervalIntegral.integral_interval_sub_left
      ((continuous_sweepScaleDensity α 1).intervalIntegrable 0 1)
      ((continuous_sweepScaleDensity α 1).intervalIntegrable 0 y)]
    change (∫ t in y..1, r t) = _
    simpa only [tail, smul_eq_mul, mul_zero, mul_one, zero_add, sub_add_cancel, add_comm y] using
      (intervalIntegral.smul_integral_comp_mul_add r (a := 0) (b := 1) (1 - y) y).symm
  rw [sweepGreen, ite_eq_left hy.1.le, hs, sweepScale_eq_mul_scaleAverage α y]
  unfold K r
  have h₁ : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
  field_simp [hy.1.ne', h₁, (sweepScale_pos α 1 one_pos).ne', (exp_pos _).ne']

private theorem integrableOn_sweepGreen_atZero (α : ℝ) :
    IntegrableOn (sweepGreen α 1 0) (Ioo (0 : ℝ) 1) := by
  obtain ⟨K, hK, he⟩ := exists_continuous_sweepGreen_atZero α
  refine ((hK.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  exact he hy

private theorem integrableOn_sweepGreen_dominant {α x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (sweepGreen α 1 x) (Ioo (0 : ℝ) 1) := by
  have hm := (measurable_sweepGreen_dominant α).comp (measurable_const.prodMk measurable_id)
    (f := fun y => (x, y))
  apply (integrableOn_sweepGreen_atZero α).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  change ‖sweepGreen α 1 x y‖ ≤ sweepGreen α 1 0 y
  rw [Real.norm_of_nonneg (sweepGreen_nonneg α 1 hx ⟨hy.1.le, hy.2.le⟩)]
  exact sweepGreen_le_atZero hy

private theorem poissonPotential_one (α : ℝ) (f : ℝ → ℝ) : poissonPotential α f 1 = 0 :=
  intervalIntegral.integral_same

private theorem poissonPotential_bounds {α x C : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hf0 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ f y)
    (hfC : ∀ y ∈ Ioo (0 : ℝ) 1, (1 - y) * f y ≤ C) (hC : 0 ≤ C)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    poissonPotential α f x ∈ Icc 0 (C * sweepMeanTime α 1) := by
  rw [poissonPotential_eq_integral hf hf0 hx]
  have hg (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : 0 ≤ sweepGreen α 1 x y :=
    sweepGreen_nonneg α 1 hx ⟨hy.1.le, hy.2.le⟩
  have hc (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : 0 ≤ (1 - y) * f y :=
    mul_nonneg (sub_nonneg.mpr hy.2.le) (hf0 y ⟨hy.1.le, hy.2.le⟩)
  refine ⟨setIntegral_nonneg measurableSet_Ioo
    (fun y hy => mul_nonneg (hg y hy) (hc y hy)), ?_⟩
  have hG := integrableOn_sweepGreen_atZero α
  have hbound (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      sweepGreen α 1 x y * ((1 - y) * f y) ≤ C * sweepGreen α 1 0 y := by
    calc
      _ ≤ sweepGreen α 1 x y * C := mul_le_mul_of_nonneg_left (hfC y hy) (hg y hy)
      _ = C * sweepGreen α 1 x y := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (sweepGreen_le_atZero hy) hC
  have hi : IntegrableOn (fun y => sweepGreen α 1 x y * ((1 - y) * f y)) (Ioo (0 : ℝ) 1) := by
    have hm : Measurable (sweepGreen α 1 x) :=
      (measurable_sweepGreen_dominant α).comp (measurable_const.prodMk measurable_id)
    have hc' : Continuous (fun y => (1 - y) * f y) :=
      (continuous_const.sub continuous_id).mul hf.continuous
    have hm' := hm.mul hc'.measurable
    apply (hG.const_mul C).mono' hm'.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    change ‖sweepGreen α 1 x y * ((1 - y) * f y)‖ ≤ C * sweepGreen α 1 0 y
    rw [Real.norm_of_nonneg (mul_nonneg (hg y hy) (hc y hy))]
    exact hbound y hy
  rw [sweepMeanTime, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  exact setIntegral_mono_on hi (hG.const_mul C) measurableSet_Ioo hbound

/-! ### Occupation integrals for the martingale problem -/

section Occupation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {α : ℝ}

private noncomputable def occupation (g : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in (0 : ℝ)..(t : ℝ), g (X (Real.toNNReal s) ω)

private theorem integrable_state [IsFiniteMeasure μ] (h : IsWrightFisherDriftSolution
    (conditionedSweepDrift α 1) ℱ μ X) {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ≥0) :
    Integrable (fun ω => g (X t ω)) μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
    (K := Icc (0 : ℝ) 1) (f := fun y => ‖g y‖) hg.norm.continuousOn
  apply (integrable_const C).mono'
    (hg.comp_stronglyMeasurable ((h.2.2.1 t).mono (ℱ.le t))).aestronglyMeasurable
  exact ae_of_all _ fun ω => hC (mem_image_of_mem _ (h.1 t ω))

private theorem poissonOccupation_martingale [IsFiniteMeasure μ]
    (h : IsWrightFisherDriftSolution (conditionedSweepDrift α 1) ℱ μ X)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Martingale (fun t ω => poissonPotential α f (X t ω) +
      occupation (fun x => (1 - x) * f x) X t ω) ℱ μ := by
  have hM := h.2.2.2 _ (contDiff_poissonPotential (α := α) hf)
  simp only [diffusionGenerator_poissonPotential hf, neg_mul, intervalIntegral.integral_neg] at hM
  have hC := (contDiff_poissonPotential (α := α) hf).continuous
  have h0 := martingale_const_fun ℱ μ
    (hC.comp_stronglyMeasurable (h.2.2.1 0)) (integrable_state h hC 0)
  convert hM.add h0 using 1
  funext t ω
  simp only [Pi.add_apply, sub_neg_eq_add]
  unfold occupation
  ring

private theorem integrable_occupation [IsFiniteMeasure μ]
    (h : IsWrightFisherDriftSolution (conditionedSweepDrift α 1) ℱ μ X)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (t : ℝ≥0) :
    Integrable (occupation (fun x => (1 - x) * f x) X t) μ := by
  convert ((poissonOccupation_martingale h hf).integrable t).sub
    (integrable_state h (contDiff_poissonPotential (α := α) hf).continuous t) using 1
  funext ω
  simp only [Pi.sub_apply, add_sub_cancel_left]

private theorem integral_occupation [IsProbabilityMeasure μ]
    (h : IsWrightFisherDriftSolution (conditionedSweepDrift α 1) ℱ μ X)
    (hzero : ∀ᵐ ω ∂μ, X 0 ω = 0) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (t : ℝ≥0) :
    (∫ ω, occupation (fun x => (1 - x) * f x) X t ω ∂μ) =
      poissonPotential α f 0 - ∫ ω, poissonPotential α f (X t ω) ∂μ := by
  have hM := (poissonOccupation_martingale h hf).setIntegral_eq
    (i := 0) (j := t) zero_le (s := univ) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hM
  rw [integral_add (integrable_state h (contDiff_poissonPotential hf).continuous t)
    (integrable_occupation h hf t)] at hM
  have he : (fun ω => poissonPotential α f (X 0 ω) +
      occupation (fun x => (1 - x) * f x) X 0 ω) =ᵐ[μ] fun _ => poissonPotential α f 0 := by
    filter_upwards [hzero] with ω hω
    simp [hω, occupation]
  rw [integral_congr_ae he] at hM
  simp at hM
  linarith

private def occupationPolynomial (n : ℕ) (x : ℝ) : ℝ := ∑ i ∈ Finset.range (n + 1), x ^ i

private theorem contDiff_occupationPolynomial (n : ℕ) :
    ContDiff ℝ 1 (occupationPolynomial n) := by
  unfold occupationPolynomial
  fun_prop

private theorem occupationPolynomial_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ occupationPolynomial n x :=
  Finset.sum_nonneg fun _ _ => pow_nonneg hx _

private theorem occupationPolynomial_cost (n : ℕ) (x : ℝ) :
    (1 - x) * occupationPolynomial n x = 1 - x ^ (n + 1) := by
  rw [mul_comm, occupationPolynomial, geom_sum_mul_neg]

private theorem occupation_intervalIntegrable
    (h : IsWrightFisherDriftSolution (conditionedSweepDrift α 1) ℱ μ X) {g : ℝ → ℝ}
    (hg : Continuous g) (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun t => g (X (Real.toNNReal t) ω)) volume a b :=
  (hg.comp ((h.2.1 ω).comp continuous_real_toNNReal)).intervalIntegrable a b

private theorem occupation_nonneg
    (h : IsWrightFisherDriftSolution (conditionedSweepDrift α 1) ℱ μ X) {g : ℝ → ℝ}
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x) (t : ℝ≥0) (ω : Ω) :
    0 ≤ occupation g X t ω :=
  intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ => hg _ (h.1 _ _)

private theorem occupation_mono_time
    (h : IsWrightFisherDriftSolution (conditionedSweepDrift α 1) ℱ μ X) {g : ℝ → ℝ}
    (hg : Continuous g) (hg0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x) {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    occupation g X s ω ≤ occupation g X t ω := by
  unfold occupation
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (occupation_intervalIntegrable h hg ω 0 s) (occupation_intervalIntegrable h hg ω s t)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr hst)
    (fun _ _ => hg0 _ (h.1 _ _)))

private theorem poissonPotential_pos (α : ℝ) {x : ℝ} (hx : x < 1) :
    0 < poissonPotential α (fun _ => 1) x := by
  have hs (t : ℝ) : 0 < poissonSlope α (fun _ => 1) t := by
    have hw (z : ℝ) : 0 < poissonWeight α (fun _ => 1) z := by
      unfold poissonWeight
      exact div_pos (mul_pos (sq_pos_of_pos (scaleAverage_pos α z)) one_pos) (exp_pos _)
    unfold poissonSlope
    refine div_pos (mul_pos (mul_pos zero_lt_two (exp_pos _)) ?_)
      (sq_pos_of_pos (scaleAverage_pos α t))
    apply intervalIntegral.integral_pos zero_lt_one
    · exact (continuous_id.mul ((contDiff_poissonWeight (α := α) (contDiff_const (c := (1 : ℝ))
        (n := 1))).continuous.comp (continuous_const.mul continuous_id))).continuousOn
    · exact fun z hz => mul_nonneg hz.1.le (hw _).le
    · exact ⟨1, right_mem_Icc.mpr zero_le_one, mul_pos one_pos (hw _)⟩
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    ((contDiff_poissonSlope (contDiff_const (c := (1 : ℝ)) (n := 1))).continuous.intervalIntegrable
      x 1) (fun t _ => hs t) hx

/-! ### Absorption at one -/

/-- The finite observation argument for absorption in `KimuraFixationProcess` also applies
when conditional expectations are decreasing. -/
private theorem integral_finite_crossing [IsProbabilityMeasure μ] {Y : ℝ≥0 → Ω → ℝ}
    (hY : StronglyAdapted ℱ Y) (hi : ∀ t, Integrable (Y t) μ)
    (hdec : ∀ ⦃s t⦄, s ≤ t → ∀ ⦃E : Set Ω⦄, MeasurableSet[ℱ s] E →
      (∫ ω in E, Y t ω ∂μ) ≤ ∫ ω in E, Y s ω ∂μ)
    (t : ℝ≥0) (δ : ℝ) (S : Finset ℝ≥0) (ht : ∀ r ∈ S, r ≤ t) :
    (∫ ω in {ω | ∃ r ∈ S, Y r ω ≤ δ}, Y t ω ∂μ) ≤
      ∫ _ in {ω | ∃ r ∈ S, Y r ω ≤ δ}, δ ∂μ := by
  classical
  revert ht
  induction S using Finset.induction_on_max with
  | empty => simp
  | @insert a S hmax ih =>
    intro ht
    let E : Set Ω := {ω | ∃ r ∈ S, Y r ω ≤ δ}
    let A : Set Ω := {ω | Y a ω ≤ δ} \ E
    have hE : MeasurableSet[ℱ a] E := by
      have he : E = ⋃ r ∈ S, {ω | Y r ω ≤ δ} := by ext; simp [E]
      rw [he]
      exact Finset.measurableSet_biUnion S fun r hr =>
        measurableSet_le ((hY r).mono (ℱ.mono (hmax r hr).le)).measurable measurable_const
    have hA : MeasurableSet[ℱ a] A :=
      (measurableSet_le (hY a).measurable measurable_const).diff hE
    have hd : Disjoint E A := disjoint_sdiff_right
    have he : {ω | ∃ r ∈ insert a S, Y r ω ≤ δ} = E ∪ A := by
      ext ω
      simp only [Finset.mem_insert, or_and_right, exists_or, exists_eq_left]
      change (Y a ω ≤ δ ∨ ω ∈ E) ↔ ω ∈ E ∨ (Y a ω ≤ δ ∧ ω ∉ E)
      tauto
    have ha := ℱ.le a A hA
    rw [he, setIntegral_union hd ha (hi t).integrableOn (hi t).integrableOn,
      setIntegral_union hd ha (integrable_const δ).integrableOn (integrable_const δ).integrableOn]
    refine add_le_add (ih (fun r hr => ht r (Finset.mem_insert_of_mem hr))) ?_
    exact (hdec (ht a (Finset.mem_insert_self a S)) hA).trans
      (setIntegral_mono_on (hi a).integrableOn (integrable_const δ).integrableOn ha
        fun _ hω => hω.1)

private theorem ae_absorption_of_setIntegral_le [IsProbabilityMeasure μ] {Y : ℝ≥0 → Ω → ℝ}
    (hY : StronglyAdapted ℱ Y) (hi : ∀ t, Integrable (Y t) μ)
    (hdec : ∀ ⦃s t⦄, s ≤ t → ∀ ⦃E : Set Ω⦄, MeasurableSet[ℱ s] E →
      (∫ ω in E, Y t ω ∂μ) ≤ ∫ ω in E, Y s ω ∂μ)
    (hY0 : ∀ t ω, 0 ≤ Y t ω) (hc : ∀ ω, Continuous fun t => Y t ω) :
    ∀ᵐ ω ∂μ, ∀ s t, s ≤ t → Y s ω = 0 → Y t ω = 0 := by
  classical
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  have hfixed (t : ℝ≥0) : ∀ᵐ ω ∂μ, ∀ s, s < t → Y s ω = 0 → Y t ω = 0 := by
    let E (δ : ℝ) : Set Ω := ⋃ k, {ω | Y (min (u k) t) ω ≤ δ}
    have hm (δ : ℝ) : MeasurableSet (E δ) :=
      MeasurableSet.iUnion fun k => measurableSet_le
        ((hY (min (u k) t)).mono (ℱ.le _)).measurable measurable_const
    have hb (δ : ℝ) (hδ : 0 ≤ δ) : (∫ ω in E δ, Y t ω ∂μ) ≤ δ := by
      let S (n : ℕ) : Finset ℝ≥0 := (Finset.range n).image (fun k => min (u k) t)
      let A (n : ℕ) : Set Ω := {ω | ∃ r ∈ S n, Y r ω ≤ δ}
      have ha (n : ℕ) : MeasurableSet (A n) := by
        have he : A n = ⋃ r ∈ S n, {ω | Y r ω ≤ δ} := by ext; simp [A]
        rw [he]
        exact Finset.measurableSet_biUnion _ fun r _ =>
          measurableSet_le ((hY r).mono (ℱ.le _)).measurable measurable_const
      have hmA : Monotone A := by
        intro n m hnm ω hω
        obtain ⟨r, hr, hval⟩ := hω
        exact ⟨r, Finset.image_subset_image (Finset.range_mono hnm) hr, hval⟩
      have he : E δ = ⋃ n, A n := by
        ext ω
        simp only [E, A, S, mem_iUnion, mem_ofPred_eq, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨k, hk⟩
          exact ⟨k + 1, _, ⟨k, Nat.lt_succ_self _, rfl⟩, hk⟩
        · rintro ⟨_, _, ⟨k, _, rfl⟩, hk⟩
          exact ⟨k, hk⟩
      rw [he]
      apply le_of_tendsto (tendsto_setIntegral_of_monotone ha hmA (hi t).integrableOn)
      refine Eventually.of_forall fun n => (integral_finite_crossing hY hi hdec t δ (S n)
        (fun r hr => ?_)).trans ?_
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
        exact min_le_right _ _
      · exact (setIntegral_le_integral (integrable_const δ) (ae_of_all _ fun _ => hδ)).trans_eq
          (by simp)
    let D := ⋂ m : ℕ, E (1 / ((m : ℝ) + 1))
    have hD : MeasurableSet D := MeasurableSet.iInter fun _ => hm _
    have hzero : (∫ ω in D, Y t ω ∂μ) = 0 := by
      refine le_antisymm (ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat ?_)
        (integral_nonneg (hY0 t))
      exact Eventually.of_forall fun m => (setIntegral_mono_set (hi t).integrableOn
        (ae_of_all _ (hY0 t)) (ae_of_all _ fun _ hω => mem_iInter.mp hω m)).trans
          (hb _ (by positivity))
    have hz := (ae_restrict_iff' hD).mp
      ((setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (hY0 t)) (hi t).integrableOn).mp hzero)
    filter_upwards [hz] with ω hω
    intro s hst hs
    apply hω
    refine mem_iInter.mpr fun m => ?_
    obtain ⟨k, hk⟩ := hu.exists_mem_open ((isOpen_lt (hc ω) continuous_const).inter isOpen_Iio)
      (show ({r | Y r ω < 1 / ((m : ℝ) + 1)} ∩ Iio t).Nonempty from
        ⟨s, by simp only [mem_ofPred_eq, hs]; positivity, hst⟩)
    refine mem_iUnion.mpr ⟨k, ?_⟩
    change Y (min (u k) t) ω ≤ _
    rw [min_eq_left (show u k ≤ t from hk.2.le)]
    exact hk.1.le
  filter_upwards [ae_all_iff.mpr fun k => hfixed (u k)] with ω hω
  intro s t hst hs
  rcases hst.eq_or_lt with rfl | hst
  · exact hs
  · by_contra ht
    obtain ⟨k, hk⟩ := hu.exists_mem_open ((isOpen_ne_fun (hc ω) continuous_const).inter isOpen_Ioi)
      (show ({r | Y r ω ≠ 0} ∩ Ioi s).Nonempty from ⟨t, ht, hst⟩)
    exact hk.1 (hω k s hk.2 hs)

private theorem ae_absorption_atOne [IsProbabilityMeasure μ]
    (h : IsWrightFisherDriftSolution (conditionedSweepDrift α 1) ℱ μ X) :
    ∀ᵐ ω ∂μ, ∀ s t, s ≤ t → X s ω = 1 → X t ω = 1 := by
  let f : ℝ → ℝ := fun _ => 1
  let g : ℝ → ℝ := fun x => (1 - x) * f x
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => poissonPotential α f (X t ω)
  have hf : ContDiff ℝ 1 f := contDiff_const
  have hcont := (contDiff_poissonPotential (α := α) hf).continuous
  have hY : StronglyAdapted ℱ Y := fun t => hcont.comp_stronglyMeasurable (h.2.2.1 t)
  have hi (t : ℝ≥0) : Integrable (Y t) μ := integrable_state h hcont t
  have hgc : Continuous g := by unfold g f; fun_prop
  have hg0 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ g x :=
    mul_nonneg (sub_nonneg.mpr hx.2) zero_le_one
  have hY0 (t : ℝ≥0) (ω : Ω) : 0 ≤ Y t ω :=
    (poissonPotential_bounds hf (fun _ _ => zero_le_one)
      (fun _ hy => by simpa [f] using hy.1.le) zero_le_one (h.1 t ω)).1
  have hdec ⦃s t : ℝ≥0⦄ (hst : s ≤ t) ⦃E : Set Ω⦄ (hE : MeasurableSet[ℱ s] E) :
      (∫ ω in E, Y t ω ∂μ) ≤ ∫ ω in E, Y s ω ∂μ := by
    have hm := (poissonOccupation_martingale h hf).setIntegral_eq hst hE
    change (∫ ω in E, Y s ω + occupation g X s ω ∂μ) =
      ∫ ω in E, Y t ω + occupation g X t ω ∂μ at hm
    rw [integral_add (hi s).integrableOn (integrable_occupation h hf s).integrableOn,
      integral_add (hi t).integrableOn (integrable_occupation h hf t).integrableOn] at hm
    have hb := setIntegral_mono_on (integrable_occupation h hf s).integrableOn
      (integrable_occupation h hf t).integrableOn (ℱ.le s E hE)
      (fun ω _ => occupation_mono_time h hgc hg0 hst ω)
    linarith
  filter_upwards [ae_absorption_of_setIntegral_le hY hi hdec hY0
    (fun ω => hcont.comp (h.2.1 ω))] with ω hω
  intro s t hst hs
  have he : Y s ω = 0 := by
    change poissonPotential α f (X s ω) = 0
    rw [hs, poissonPotential_one]
  have hz := hω s t hst he
  refine (h.1 t ω).2.eq_or_lt.resolve_right fun ht => ?_
  exact (poissonPotential_pos α ht).ne' hz

/-! ### Approximation of the time to fixation -/

private def occupationCost (n : ℕ) (x : ℝ) : ℝ := (1 - x) * occupationPolynomial n x

private theorem occupationCost_bounds (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    occupationCost n x ∈ Icc (0 : ℝ) 1 := by
  simp only [occupationCost, occupationPolynomial_cost, mem_Icc, sub_nonneg]
  exact ⟨pow_le_one₀ hx.1 hx.2, sub_le_self _ (pow_nonneg hx.1 _)⟩

private theorem occupationCost_tendsto_one {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun n => occupationCost n x) atTop (𝓝 1) := by
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 hx.2).comp (tendsto_add_atTop_nat 1)
  simpa only [occupationCost, occupationPolynomial_cost, sub_zero, Function.comp_apply] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub hp

private theorem occupationCost_mono {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Monotone (fun n => occupationCost n x) := by
  intro n m hnm
  simp only [occupationCost, occupationPolynomial_cost, sub_le_sub_iff_left]
  exact pow_le_pow_of_le_one hx.1 hx.2 (Nat.succ_le_succ hnm)

private theorem occupation_mono_cost
    (h : IsWrightFisherDriftSolution (conditionedSweepDrift α 1) ℱ μ X)
    {g k : ℝ → ℝ} (hg : Continuous g) (hk : Continuous k)
    (hle : ∀ x ∈ Icc (0 : ℝ) 1, g x ≤ k x) (t : ℝ≥0) (ω : Ω) :
    occupation g X t ω ≤ occupation k X t ω :=
  intervalIntegral.integral_mono_on t.coe_nonneg
    (occupation_intervalIntegrable h hg ω 0 t) (occupation_intervalIntegrable h hk ω 0 t)
    (fun _ _ => hle _ (h.1 _ _))

private theorem continuous_occupationCost (n : ℕ) : Continuous (occupationCost n) :=
  (continuous_const.sub continuous_id).mul (contDiff_occupationPolynomial n).continuous

private theorem occupationCost_tendsto_at_fixed_time
    (h : IsWrightFisherDriftSolution (conditionedSweepDrift α 1) ℱ μ X) (ω : Ω) (t : ℝ≥0)
    (ht : ∀ s < t, X s ω < 1) :
    Tendsto (fun n => occupation (occupationCost n) X t ω) atTop (𝓝 (t : ℝ)) := by
  have hc : ∀ n, Continuous (fun s : ℝ => occupationCost n (X (Real.toNNReal s) ω)) :=
    fun n => (continuous_occupationCost n).comp ((h.2.1 ω).comp continuous_real_toNNReal)
  let ν := volume.restrict (Ioo (0 : ℝ) (t : ℝ))
  have hi : Integrable (fun _ : ℝ => (1 : ℝ)) ν :=
    (continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have hl :
      Tendsto (fun n => ∫ s, occupationCost n (X (Real.toNNReal s) ω) ∂ν) atTop
        (𝓝 (∫ _, (1 : ℝ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun n => (hc n).aestronglyMeasurable) ?_ hi ?_
    · exact Eventually.of_forall fun n => ae_of_all _ fun s => by
        have hs := occupationCost_bounds n (h.1 (Real.toNNReal s) ω)
        rw [Real.norm_of_nonneg hs.1]
        exact hs.2
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      apply occupationCost_tendsto_one
      refine ⟨(h.1 _ _).1, ht _ ?_⟩
      exact_mod_cast (show (Real.toNNReal s : ℝ) < (t : ℝ) by
        rw [Real.coe_toNNReal s hs.1.le]
        exact hs.2)
  simpa [occupation, ν, intervalIntegral.integral_of_le t.coe_nonneg, integral_Ioc_eq_integral_Ioo,
    t.coe_nonneg] using hl

private theorem occupationCost_sequence_mono
    (h : IsWrightFisherDriftSolution (conditionedSweepDrift α 1) ℱ μ X) (ω : Ω) :
    Monotone (fun n : ℕ => occupation (occupationCost n) X n ω) := by
  intro n m hnm
  calc
    occupation (occupationCost n) X n ω ≤ occupation (occupationCost n) X m ω :=
      occupation_mono_time h (continuous_occupationCost n)
        (fun _ hy => (occupationCost_bounds n hy).1) (by exact_mod_cast hnm) ω
    _ ≤ occupation (occupationCost m) X m ω :=
      occupation_mono_cost h (continuous_occupationCost n) (continuous_occupationCost m)
        (fun _ hy => occupationCost_mono hy hnm) m ω

private theorem lintegral_iSup_ofReal_le {A : ℕ → Ω → ℝ} {C : ℝ}
    (hi : ∀ n, Integrable (A n) μ) (h0 : ∀ n, 0 ≤ᵐ[μ] A n)
    (hm : ∀ᵐ ω ∂μ, Monotone fun n => A n ω)
    (hb : ∀ n, (∫ ω, A n ω ∂μ) ≤ C) :
    (∫⁻ ω, ⨆ n, ENNReal.ofReal (A n ω) ∂μ) ≤ ENNReal.ofReal C := by
  rw [lintegral_iSup' (fun n => (hi n).aemeasurable.ennreal_ofReal)
    (hm.mono fun _ hmono => fun _ _ hnm => ENNReal.ofReal_le_ofReal (hmono hnm))]
  refine iSup_le fun n => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (h0 n)]
  exact ENNReal.ofReal_le_ofReal (hb n)

private theorem integrable_of_monotone_integrals_le {A : ℕ → Ω → ℝ} {T : Ω → ℝ} {C : ℝ}
    (hi : ∀ n, Integrable (A n) μ) (h0 : ∀ n, 0 ≤ᵐ[μ] A n)
    (hm : ∀ᵐ ω ∂μ, Monotone fun n => A n ω)
    (hb : ∀ n, (∫ ω, A n ω ∂μ) ≤ C)
    (hT0 : 0 ≤ᵐ[μ] T) (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => A n ω) atTop (𝓝 (T ω))) :
    Integrable T μ := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n => (hi n).1) hlim, ?_⟩
  have he : (fun ω => ‖T ω‖ₑ) =ᵐ[μ] fun ω => ⨆ n, ENNReal.ofReal (A n ω) := by
    filter_upwards [hT0, hm, hlim] with ω hω hmono hωlim
    rw [← ofReal_norm, Real.norm_of_nonneg hω]
    exact tendsto_nhds_unique ((ENNReal.continuous_ofReal.tendsto (T ω)).comp hωlim)
      (tendsto_atTop_iSup (fun _ _ hnm => ENNReal.ofReal_le_ofReal (hmono hnm)))
  rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae he]
  exact lt_of_le_of_lt (lintegral_iSup_ofReal_le hi h0 hm hb) ENNReal.ofReal_lt_top

private theorem poissonPotential_occupationPolynomial_bounds {α x : ℝ} (n : ℕ)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    poissonPotential α (occupationPolynomial n) x ∈ Icc 0 (sweepMeanTime α 1) := by
  simpa only [one_mul] using poissonPotential_bounds (contDiff_occupationPolynomial n)
    (fun _ hy => occupationPolynomial_nonneg n hy.1)
    (fun _ hy => (occupationCost_bounds n ⟨hy.1.le, hy.2.le⟩).2) zero_le_one hx

private theorem ae_hits_one [IsProbabilityMeasure μ]
    (h : IsWrightFisherDriftSolution (conditionedSweepDrift α 1) ℱ μ X)
    (hzero : ∀ᵐ ω ∂μ, X 0 ω = 0) : ∀ᵐ ω ∂μ, ∃ t, X t ω = 1 := by
  let A (n : ℕ) := occupation (occupationCost n) X n
  have hi (n : ℕ) : Integrable (A n) μ :=
    integrable_occupation h (contDiff_occupationPolynomial n) n
  have h0 (n : ℕ) : 0 ≤ᵐ[μ] A n := ae_of_all _ fun ω =>
    occupation_nonneg h (fun _ hx => (occupationCost_bounds n hx).1) n ω
  have hb (n : ℕ) : (∫ ω, A n ω ∂μ) ≤ sweepMeanTime α 1 := by
    change (∫ ω, occupation (fun x => (1 - x) * occupationPolynomial n x) X n ω ∂μ) ≤ _
    rw [integral_occupation h hzero (contDiff_occupationPolynomial n)]
    exact (sub_le_self _ (integral_nonneg fun ω =>
      (poissonPotential_occupationPolynomial_bounds (α := α) n (h.1 _ ω)).1)).trans
        (poissonPotential_occupationPolynomial_bounds n ⟨le_rfl, zero_le_one⟩).2
  have hlt := lt_of_le_of_lt (lintegral_iSup_ofReal_le hi h0
    (ae_of_all _ (occupationCost_sequence_mono h)) hb) ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.iSup fun n => (hi n).aemeasurable.ennreal_ofReal)
    hlt.ne] with ω hω
  by_contra hn
  have hbelow (s : ℝ≥0) : X s ω < 1 :=
    lt_of_le_of_ne (h.1 s ω).2 (fun he => hn ⟨s, he⟩)
  let L : ℝ≥0 := Real.toNNReal ((⨆ n, ENNReal.ofReal (A n ω)).toReal + 1)
  have hl : (L : ℝ) = (⨆ n, ENNReal.ofReal (A n ω)).toReal + 1 :=
    Real.coe_toNNReal _ (by positivity)
  have hL : ENNReal.ofReal (L : ℝ) ≤ ⨆ n, ENNReal.ofReal (A n ω) := by
    apply le_of_tendsto ((ENNReal.continuous_ofReal.tendsto (L : ℝ)).comp
      (occupationCost_tendsto_at_fixed_time h ω L fun s _ => hbelow s))
    filter_upwards [(tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ≥0))) L] with n hn
    exact (ENNReal.ofReal_le_ofReal (occupation_mono_time h (continuous_occupationCost n)
      (fun _ hx => (occupationCost_bounds n hx).1) hn ω)).trans (le_iSup (fun i => ENNReal.ofReal
        (A i ω)) n)
  have hc := ENNReal.toReal_mono hω.ne hL
  rw [ENNReal.toReal_ofReal L.coe_nonneg, hl] at hc
  linarith

private theorem ae_occupationCost_tendsto_fixationTime [IsProbabilityMeasure μ]
    (h : IsWrightFisherDriftSolution (conditionedSweepDrift α 1) ℱ μ X)
    (hzero : ∀ᵐ ω ∂μ, X 0 ω = 0) :
    ∀ᵐ ω ∂μ, (∀ t ≥ fixationTime X ω, X t ω = 1) ∧
      Tendsto (fun n : ℕ => occupation (occupationCost n) X n ω) atTop
        (𝓝 (fixationTime X ω : ℝ)) := by
  filter_upwards [ae_hits_one h hzero, ae_absorption_atOne h] with ω hhit habs
  have hB : BddBelow {t | X t ω = 1} := ⟨0, fun _ _ => zero_le⟩
  have hclosed : IsClosed {t | X t ω = 1} := isClosed_eq (h.2.1 ω) continuous_const
  have ht : X (fixationTime X ω) ω = 1 := hclosed.csInf_mem hhit hB
  have hafter (s : ℝ≥0) (hs : fixationTime X ω ≤ s) : X s ω = 1 :=
    habs _ _ hs ht
  have hbefore (s : ℝ≥0) (hs : s < fixationTime X ω) : X s ω < 1 :=
    lt_of_le_of_ne (h.1 s ω).2 fun he => (not_le_of_gt hs) (csInf_le hB he)
  refine ⟨hafter, (occupationCost_tendsto_at_fixed_time h ω _ hbefore).congr' ?_⟩
  filter_upwards [(tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ≥0))) (fixationTime X ω)]
    with n hn
  simp only [occupation, NNReal.coe_natCast]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (occupation_intervalIntegrable h (continuous_occupationCost n) ω 0 (fixationTime X ω))
    (occupation_intervalIntegrable h (continuous_occupationCost n) ω (fixationTime X ω) n)]
  suffices (∫ s in (fixationTime X ω : ℝ)..(n : ℝ), occupationCost n (X s.toNNReal ω)) = 0 by
    rw [this, add_zero]
  rw [← intervalIntegral.integral_zero]
  apply intervalIntegral.integral_congr
  intro s hs
  have hn' : (fixationTime X ω : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [uIcc_of_le hn'] at hs
  have hst : fixationTime X ω ≤ Real.toNNReal s := by
    exact_mod_cast (show (fixationTime X ω : ℝ) ≤ (Real.toNNReal s : ℝ) by
      rw [Real.coe_toNNReal s ((fixationTime X ω).coe_nonneg.trans hs.1)]
      exact hs.1)
  simp [hafter _ hst, occupationCost]

/-! ### The second moment of a smooth occupation integral -/

private theorem continuous_primitive {b : ℝ → ℝ} (hb : Continuous b) :
    Continuous (fun t => ∫ s in (0 : ℝ)..t, b s) :=
  continuous_iff_continuousAt.2 fun t => (hb.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt

private theorem two_mul_integral_mul_primitive {b : ℝ → ℝ} (hb : Continuous b) (t : ℝ) :
    2 * (∫ s in (0 : ℝ)..t, b s * (∫ r in (0 : ℝ)..s, b r)) =
      (∫ s in (0 : ℝ)..t, b s) ^ 2 := by
  have hD (s : ℝ) : HasDerivAt (fun y => (∫ r in (0 : ℝ)..y, b r) ^ 2)
      (2 * (b s * (∫ r in (0 : ℝ)..s, b r))) s := by
    convert ((hb.integral_hasStrictDerivAt 0 s).hasDerivAt.pow 2) using 1
    ring
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x)
      ((continuous_const.mul (hb.mul (continuous_primitive hb))).intervalIntegrable 0 t)]
  simp

private theorem occupation_le_time
    (h : IsWrightFisherDriftSolution (conditionedSweepDrift α 1) ℱ μ X) {g : ℝ → ℝ}
    (hg : Continuous g) (hg1 : ∀ x ∈ Icc (0 : ℝ) 1, g x ≤ 1) (t : ℝ≥0) (ω : Ω) :
    occupation g X t ω ≤ (t : ℝ) := by
  calc
    _ ≤ occupation (fun _ => 1) X t ω := occupation_mono_cost h hg continuous_const hg1 t ω
    _ = _ := by simp [occupation]

private theorem martingale_integral_mul_eq [IsFiniteMeasure μ] {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ μ) {s t : ℝ≥0} (hst : s ≤ t) {q : Ω → ℝ}
    (hq : StronglyMeasurable[ℱ s] q) {C : ℝ} (hb : ∀ᵐ ω ∂μ, ‖q ω‖ ≤ C) :
    (∫ ω, q ω * M t ω ∂μ) = ∫ ω, q ω * M s ω ∂μ := by
  have hi : Integrable (q * M t) μ :=
    (hM.integrable t).bdd_mul (hq.mono (ℱ.le s)).aestronglyMeasurable hb
  have he := integral_congr_ae
    ((condExp_mul_of_stronglyMeasurable_left hq hi (hM.integrable t)).trans
      ((hM.condExp_ae_eq hst).mono fun ω hω => congrArg (q ω * ·) hω))
  rw [integral_condExp (ℱ.le s)] at he
  exact he

private theorem integral_occupation_sq [IsProbabilityMeasure μ]
    (h : IsWrightFisherDriftSolution (conditionedSweepDrift α 1) ℱ μ X)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (U : ℝ → ℝ) (hU : U = poissonPotential α f)
    (g : ℝ → ℝ) (hg : g = fun x => (1 - x) * f x)
    (hg01 : ∀ x ∈ Icc (0 : ℝ) 1, g x ∈ Icc 0 1) {C : ℝ}
    (hU0C : ∀ x ∈ Icc (0 : ℝ) 1, U x ∈ Icc 0 C) (t : ℝ≥0) :
    (∫ ω, occupation g X t ω ^ 2 ∂μ) =
      2 * ((∫ ω, occupation (fun x => g x * U x) X t ω ∂μ) -
        ∫ ω, occupation g X t ω * U (X t ω) ∂μ) := by
  subst U
  subst g
  let g : ℝ → ℝ := fun x => (1 - x) * f x
  let U := poissonPotential α f
  let A := occupation g X
  let M : ℝ≥0 → Ω → ℝ := fun s ω => U (X s ω) + A s ω
  change (∫ ω, A t ω ^ 2 ∂μ) =
    2 * ((∫ ω, occupation (fun x => g x * U x) X t ω ∂μ) - ∫ ω, A t ω * U (X t ω) ∂μ)
  have hM : Martingale M ℱ μ := poissonOccupation_martingale h hf
  have hg : Continuous g := (continuous_const.sub continuous_id).mul hf.continuous
  have hU : ContDiff ℝ 1 U := (contDiff_poissonPotential hf).of_le (by norm_num)
  have hA0 (s : ℝ≥0) (ω : Ω) : 0 ≤ A s ω :=
    occupation_nonneg h (fun x hx => (hg01 x hx).1) s ω
  have hAt (s : ℝ≥0) (ω : Ω) : A s ω ≤ (s : ℝ) :=
    occupation_le_time h hg (fun x hx => (hg01 x hx).2) s ω
  have hAc (ω : Ω) : Continuous (fun s => A s ω) :=
    (continuous_primitive (hg.comp ((h.2.1 ω).comp continuous_real_toNNReal))).comp
      continuous_subtype_val
  have hUc (ω : Ω) : Continuous (fun s => U (X s ω)) := hU.continuous.comp (h.2.1 ω)
  have hMjoint : Measurable (Function.uncurry M) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => (hUc ω).add (hAc ω))
      (fun s => ((hM.stronglyMeasurable s).mono (ℱ.le s)).measurable)
  have hXjoint : Measurable (Function.uncurry X) :=
    measurable_uncurry_of_continuous_of_measurable h.2.1
      (fun s => ((h.2.2.1 s).mono (ℱ.le s)).measurable)
  let D : ℝ → Ω → ℝ := fun s ω =>
    g (X s.toNNReal ω) * (M t ω - M s.toNNReal ω)
  let ν := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
  have hD : Integrable (Function.uncurry D) (ν.prod μ) := by
    have hm : Measurable (fun p : ℝ × Ω => (p.1.toNNReal, p.2)) :=
      (continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd
    have hd : Measurable (Function.uncurry D) :=
      (hg.measurable.comp (hXjoint.comp hm)).mul
        ((((hM.stronglyMeasurable t).mono (ℱ.le t)).measurable.comp measurable_snd).sub
          (hMjoint.comp hm))
    apply (integrable_const (2 * (C + (t : ℝ)))).mono' hd.aestronglyMeasurable
    have hp : ∀ᵐ p ∂ν.prod μ, p.1 ∈ Ioc (0 : ℝ) (t : ℝ) := by
      refine (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact ae_of_all _ fun _ => hs
    filter_upwards [hp] with p hp
    have hp' : (p.1.toNNReal : ℝ) ≤ (t : ℝ) := by
      rw [Real.coe_toNNReal p.1 hp.1.le]
      exact hp.2
    have hB (s : ℝ≥0) (hs : (s : ℝ) ≤ t) : ‖M s p.2‖ ≤ C + (t : ℝ) := by
      rw [Real.norm_of_nonneg (add_nonneg (hU0C _ (h.1 _ _)).1 (hA0 s p.2))]
      exact add_le_add (hU0C _ (h.1 _ _)).2 ((hAt s p.2).trans hs)
    change ‖g (X p.1.toNNReal p.2) * (M t p.2 - M p.1.toNNReal p.2)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (hg01 _ (h.1 _ _)).1]
    calc
      _ ≤ 1 * (‖M t p.2‖ + ‖M p.1.toNNReal p.2‖) :=
        mul_le_mul (hg01 _ (h.1 _ _)).2 (norm_sub_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ _ := by linarith [hB t le_rfl, hB p.1.toNNReal hp']
  have hzero : (∫ ω, ∫ s, D s ω ∂ν ∂μ) = 0 := by
    rw [← integral_integral_swap hD]
    trans ∫ _ : ℝ, (0 : ℝ) ∂ν
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs' : s.toNNReal ≤ t := by
        exact_mod_cast (show (s.toNNReal : ℝ) ≤ (t : ℝ) by
          rw [Real.coe_toNNReal s hs.1.le]
          exact hs.2)
      have hms := hg.comp_stronglyMeasurable (h.2.2.1 s.toNNReal)
      have hb : ∀ᵐ ω ∂μ, ‖g (X s.toNNReal ω)‖ ≤ (1 : ℝ) := ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (hg01 _ (h.1 _ _)).1]
        exact (hg01 _ (h.1 _ _)).2
      change (∫ ω, g (X s.toNNReal ω) * (M t ω - M s.toNNReal ω) ∂μ) = 0
      simp_rw [mul_sub]
      rw [integral_sub ((hM.integrable t).bdd_mul (hms.mono (ℱ.le _)).aestronglyMeasurable hb)
        ((hM.integrable s.toNNReal).bdd_mul (hms.mono (ℱ.le _)).aestronglyMeasurable hb),
        martingale_integral_mul_eq hM hs' hms hb, sub_self]
    · simp
  have hpath (ω : Ω) : (∫ s, D s ω ∂ν) =
      A t ω * U (X t ω) + A t ω ^ 2 / 2 - occupation (fun x => g x * U x) X t ω := by
    let b : ℝ → ℝ := fun s => g (X s.toNNReal ω)
    have hb : Continuous b := hg.comp ((h.2.1 ω).comp continuous_real_toNNReal)
    have hu : Continuous (fun s : ℝ => U (X s.toNNReal ω)) :=
      (hUc ω).comp continuous_real_toNNReal
    have he : (∫ s, D s ω ∂ν) =
        ∫ s in (0 : ℝ)..(t : ℝ), b s * M t ω -
          (b s * U (X s.toNNReal ω) + b s * (∫ r in (0 : ℝ)..s, b r)) := by
      rw [intervalIntegral.integral_of_le t.coe_nonneg]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      have ha : A s.toNNReal ω = ∫ r in (0 : ℝ)..s, b r := by
        change (∫ r in (0 : ℝ)..(s.toNNReal : ℝ), b r) = _
        rw [Real.coe_toNNReal s hs.1.le]
      change b s * (M t ω - (U (X s.toNNReal ω) + A s.toNNReal ω)) = _
      rw [ha]
      ring
    have hi₁ : IntervalIntegrable (fun s => b s * M t ω) volume 0 t :=
      (hb.mul continuous_const).intervalIntegrable 0 t
    have hi₂ : IntervalIntegrable (fun s => b s * U (X s.toNNReal ω)) volume 0 t :=
      (hb.mul hu).intervalIntegrable 0 t
    have hi₃ : IntervalIntegrable (fun s => b s * (∫ r in (0 : ℝ)..s, b r)) volume 0 t :=
      (hb.mul (continuous_primitive hb)).intervalIntegrable 0 t
    have hi₂₃ : IntervalIntegrable
        (fun s => b s * U (X s.toNNReal ω) + b s * (∫ r in (0 : ℝ)..s, b r)) volume 0 t :=
      hi₂.add hi₃
    rw [he, intervalIntegral.integral_sub hi₁ hi₂₃, intervalIntegral.integral_add hi₂ hi₃,
      intervalIntegral.integral_mul_const]
    have hSq := two_mul_integral_mul_primitive hb (t : ℝ)
    change 2 * (∫ s in (0 : ℝ)..(t : ℝ), b s * (∫ r in (0 : ℝ)..s, b r)) = A t ω ^ 2 at hSq
    change A t ω * (U (X t ω) + A t ω) -
        (occupation (fun x => g x * U x) X t ω + _) = _
    nlinarith only [hSq]
  have hiA : Integrable (A t) μ := integrable_occupation h hf t
  have hiAU : Integrable (fun ω => A t ω * U (X t ω)) μ :=
    hiA.mul_bdd (integrable_state h hU.continuous t).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hU0C _ (h.1 _ _)).1]
      exact (hU0C _ (h.1 _ _)).2)
  have hiA2 : Integrable (fun ω => A t ω ^ 2) μ := by
    simp only [pow_two]
    exact hiA.mul_bdd hiA.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hA0 t ω)]
      exact hAt t ω)
  have hiAUint : Integrable (occupation (fun x => g x * U x) X t) μ := by
    simpa only [g, mul_assoc] using integrable_occupation h (hf.mul hU) t
  simp_rw [hpath] at hzero
  have hiL : Integrable (fun ω => A t ω * U (X t ω) + A t ω ^ 2 / 2) μ :=
    hiAU.add (hiA2.div_const 2)
  rw [integral_sub hiL hiAUint, integral_add hiAU (hiA2.div_const 2), integral_div] at hzero
  linarith

/-! ### Limits of the smooth potentials -/

private noncomputable def greenMeanFrom (α x : ℝ) : ℝ :=
  ∫ y in Ioo (0 : ℝ) 1, sweepGreen α 1 x y

private theorem greenMeanFrom_zero (α : ℝ) : greenMeanFrom α 0 = sweepMeanTime α 1 := by
  rw [greenMeanFrom, sweepMeanTime, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

private theorem measurable_greenMeanFrom (α : ℝ) : Measurable (greenMeanFrom α) :=
  (measurable_sweepGreen_dominant α).stronglyMeasurable.integral_prod_right'.measurable

private theorem greenMeanFrom_bounds {α x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    greenMeanFrom α x ∈ Icc 0 (sweepMeanTime α 1) := by
  rw [← greenMeanFrom_zero, greenMeanFrom, greenMeanFrom]
  exact ⟨setIntegral_nonneg measurableSet_Ioo
    (fun _ hy => sweepGreen_nonneg α 1 hx ⟨hy.1.le, hy.2.le⟩),
    setIntegral_mono_on (integrableOn_sweepGreen_dominant hx) (integrableOn_sweepGreen_atZero α)
      measurableSet_Ioo fun _ hy => sweepGreen_le_atZero hy⟩

private theorem tendsto_integral_sweepGreen_mul {α x C : ℝ} {g : ℕ → ℝ → ℝ} {l : ℝ → ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hm : ∀ n, Measurable (g n))
    (hC : ∀ n, ∀ y ∈ Ioo (0 : ℝ) 1, ‖g n y‖ ≤ C)
    (hlim : ∀ y ∈ Ioo (0 : ℝ) 1, Tendsto (fun n => g n y) atTop (𝓝 (l y))) :
    Tendsto (fun n => ∫ y in Ioo (0 : ℝ) 1, sweepGreen α 1 x y * g n y) atTop
      (𝓝 (∫ y in Ioo (0 : ℝ) 1, sweepGreen α 1 x y * l y)) := by
  have hG : Measurable (sweepGreen α 1 x) :=
    (measurable_sweepGreen_dominant α).comp (measurable_const.prodMk measurable_id)
  refine tendsto_integral_filter_of_dominated_convergence (fun y => sweepGreen α 1 x y * C)
    (Eventually.of_forall fun n => (hG.mul (hm n)).aestronglyMeasurable) ?_
    ((integrableOn_sweepGreen_dominant hx).mul_const C) ?_
  · refine Eventually.of_forall fun n => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [norm_mul, Real.norm_of_nonneg (sweepGreen_nonneg α 1 hx ⟨hy.1.le, hy.2.le⟩)]
    exact mul_le_mul_of_nonneg_left (hC n y hy) (sweepGreen_nonneg α 1 hx ⟨hy.1.le, hy.2.le⟩)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact tendsto_const_nhds.mul (hlim y hy)

private theorem tendsto_poissonPotential_occupationPolynomial {α x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => poissonPotential α (occupationPolynomial n) x) atTop
      (𝓝 (greenMeanFrom α x)) := by
  have he (n : ℕ) := poissonPotential_eq_integral (α := α) (contDiff_occupationPolynomial n)
    (fun _ hy => occupationPolynomial_nonneg n hy.1) hx
  simp_rw [he]
  simpa only [mul_one, greenMeanFrom, occupationCost] using
    tendsto_integral_sweepGreen_mul (α := α) (C := 1) (g := occupationCost) (l := fun _ => 1) hx
      (fun n => (continuous_occupationCost n).measurable)
      (fun n y hy => by
        have h := occupationCost_bounds n ⟨hy.1.le, hy.2.le⟩
        rw [Real.norm_of_nonneg h.1]
        exact h.2)
      (fun _ hy => occupationCost_tendsto_one ⟨hy.1.le, hy.2⟩)

private theorem tendsto_poissonPotential_product (α : ℝ) :
    Tendsto (fun n => poissonPotential α
      (fun x => occupationPolynomial n x * poissonPotential α (occupationPolynomial n) x) 0) atTop
      (𝓝 (∫ y in Ioo (0 : ℝ) 1, sweepGreen α 1 0 y * greenMeanFrom α y)) := by
  have hU (n : ℕ) : ContDiff ℝ 1 (poissonPotential α (occupationPolynomial n)) :=
    (contDiff_poissonPotential (contDiff_occupationPolynomial n)).of_le (by norm_num)
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have he (n : ℕ) := poissonPotential_eq_integral (α := α)
    ((contDiff_occupationPolynomial n).mul (hU n))
    (fun _ hy => mul_nonneg (occupationPolynomial_nonneg n hy.1)
      (poissonPotential_occupationPolynomial_bounds (α := α) n hy).1) h0
  have hmul (n : ℕ) (y : ℝ) :
      (1 - y) * (occupationPolynomial n y * poissonPotential α (occupationPolynomial n) y) =
        occupationCost n y * poissonPotential α (occupationPolynomial n) y :=
    (mul_assoc _ _ _).symm
  simp_rw [he, hmul]
  refine tendsto_integral_sweepGreen_mul (α := α) (C := sweepMeanTime α 1)
    (g := fun n y => occupationCost n y * poissonPotential α (occupationPolynomial n) y) h0
    (fun n => ((continuous_occupationCost n).mul (hU n).continuous).measurable) ?_ ?_
  · intro n y hy
    have hg := occupationCost_bounds n ⟨hy.1.le, hy.2.le⟩
    have hu := poissonPotential_occupationPolynomial_bounds (α := α) n ⟨hy.1.le, hy.2.le⟩
    rw [Real.norm_of_nonneg (mul_nonneg hg.1 hu.1)]
    exact (mul_le_mul_of_nonneg_right hg.2 hu.1).trans (by simpa only [one_mul] using hu.2)
  · intro y hy
    simpa only [one_mul] using (occupationCost_tendsto_one ⟨hy.1.le, hy.2⟩).mul
      (tendsto_poissonPotential_occupationPolynomial (α := α) ⟨hy.1.le, hy.2.le⟩)

private theorem tendsto_integral_after_absorption [IsProbabilityMeasure μ]
    (h : IsWrightFisherDriftSolution (conditionedSweepDrift α 1) ℱ μ X)
    (habs : ∀ᵐ ω ∂μ, ∀ t ≥ fixationTime X ω, X t ω = 1)
    {V : ℕ → ℝ → ℝ} (hV : ∀ n, Continuous (V n)) (hVone : ∀ n, V n 1 = 0)
    {C : ℝ} (hVC : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, ‖V n x‖ ≤ C) (hC : 0 ≤ C)
    {q : ℕ → Ω → ℝ} (hq : ∀ n, AEStronglyMeasurable (q n) μ) {Q : Ω → ℝ}
    (hiQ : Integrable Q μ) (hb : ∀ᵐ ω ∂μ, ∀ n, ‖q n ω‖ ≤ Q ω) :
    Tendsto (fun n => ∫ ω, q n ω * V n (X n ω) ∂μ) atTop (𝓝 0) := by
  suffices Tendsto (fun n => ∫ ω, q n ω * V n (X n ω) ∂μ) atTop (𝓝 (∫ _ : Ω, 0 ∂μ)) by
    simpa using this
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => Q ω * C)
    (Eventually.of_forall fun n => (hq n).mul (integrable_state h (hV n) n).1)
    ?_ (hiQ.mul_const C) ?_
  · refine Eventually.of_forall fun n => ?_
    filter_upwards [hb] with ω hω
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hVC n _ (h.1 _ _)) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hω n) hC)
  · filter_upwards [habs] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ≥0))) (fixationTime X ω)]
      with n hn
    rw [hω _ hn, hVone, mul_zero]

/-- The first and second moments obtained from the smooth occupation approximations. -/
private theorem fixationTime_raw_moments [IsProbabilityMeasure μ]
    (h : IsWrightFisherDriftSolution (conditionedSweepDrift α 1) ℱ μ X)
    (hzero : ∀ᵐ ω ∂μ, X 0 ω = 0) :
    MemLp (fun ω => (fixationTime X ω : ℝ)) 2 μ ∧
      (∫ ω, (fixationTime X ω : ℝ) ∂μ) = sweepMeanTime α 1 ∧
      (∫ ω, (fixationTime X ω : ℝ) ^ 2 ∂μ) =
        2 * ∫ y in Ioo (0 : ℝ) 1, sweepGreen α 1 0 y * greenMeanFrom α y := by
  let T : Ω → ℝ := fun ω => fixationTime X ω
  let A (n : ℕ) := occupation (occupationCost n) X n
  let m := sweepMeanTime α 1
  let P := occupationPolynomial
  let U (n : ℕ) := poissonPotential α (P n)
  let Q (n : ℕ) : ℝ → ℝ := fun x => P n x * U n x
  let V (n : ℕ) := poissonPotential α (Q n)
  let B (n : ℕ) := occupation (fun x => (1 - x) * Q n x) X n
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hm0 : 0 ≤ m := (sweepMeanTime_nonneg_and_sweepTimeVariance_nonneg α 1).1
  have hA (n : ℕ) : Integrable (A n) μ :=
    integrable_occupation h (contDiff_occupationPolynomial n) n
  have hA0 (n : ℕ) (ω : Ω) : 0 ≤ A n ω :=
    occupation_nonneg h (fun _ hx => (occupationCost_bounds n hx).1) n ω
  have hAm (ω : Ω) : Monotone (fun n => A n ω) := occupationCost_sequence_mono h ω
  have hAT := ae_occupationCost_tendsto_fixationTime h hzero
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => A n ω) atTop (𝓝 (T ω)) :=
    hAT.mono fun _ hω => hω.2
  have habs : ∀ᵐ ω ∂μ, ∀ t ≥ fixationTime X ω, X t ω = 1 :=
    hAT.mono fun _ hω => hω.1
  have hcU (n : ℕ) : ContDiff ℝ 1 (U n) :=
    (contDiff_poissonPotential (contDiff_occupationPolynomial n)).of_le (by norm_num)
  have hcQ (n : ℕ) : ContDiff ℝ 1 (Q n) := (contDiff_occupationPolynomial n).mul (hcU n)
  have hU (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : U n x ∈ Icc 0 m :=
    poissonPotential_occupationPolynomial_bounds n hx
  have hV (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : V n x ∈ Icc 0 (m * m) := by
    refine poissonPotential_bounds (hcQ n)
      (fun y hy => mul_nonneg (occupationPolynomial_nonneg n hy.1) (hU n y hy).1)
      (fun y hy => ?_) hm0 hx
    change (1 - y) * (P n y * U n y) ≤ m
    rw [← mul_assoc]
    have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    exact (mul_le_mul_of_nonneg_right (occupationCost_bounds n hy').2 (hU n y hy').1).trans
      (by simpa only [one_mul] using (hU n y hy').2)
  have hAE (n : ℕ) : (∫ ω, A n ω ∂μ) = U n 0 - ∫ ω, U n (X n ω) ∂μ :=
    integral_occupation h hzero (contDiff_occupationPolynomial n) n
  have hBE (n : ℕ) : (∫ ω, B n ω ∂μ) = V n 0 - ∫ ω, V n (X n ω) ∂μ :=
    integral_occupation h hzero (hcQ n) n
  have hAb (n : ℕ) : (∫ ω, A n ω ∂μ) ≤ m := by
    rw [hAE]
    exact (sub_le_self _ (integral_nonneg fun ω => (hU n _ (h.1 _ _)).1)).trans (hU n 0 h0).2
  have hBb (n : ℕ) : (∫ ω, B n ω ∂μ) ≤ m * m := by
    rw [hBE]
    exact (sub_le_self _ (integral_nonneg fun ω => (hV n _ (h.1 _ _)).1)).trans (hV n 0 h0).2
  have hT0 : 0 ≤ᵐ[μ] T := ae_of_all _ fun ω => (fixationTime X ω).coe_nonneg
  have hiT : Integrable T μ := integrable_of_monotone_integrals_le hA
    (fun n => ae_of_all _ (hA0 n)) (ae_of_all _ hAm) hAb hT0 hlim
  have hT_bound : ∀ᵐ ω ∂μ, ∀ n, ‖A n ω‖ ≤ T ω := by
    filter_upwards [hlim] with ω hω n
    rw [Real.norm_of_nonneg (hA0 n ω)]
    exact ge_of_tendsto hω ((eventually_ge_atTop n).mono fun _ hj => hAm ω hj)
  have hU_zero : Tendsto (fun n => ∫ ω, U n (X n ω) ∂μ) atTop (𝓝 0) := by
    simpa only [one_mul] using tendsto_integral_after_absorption h habs
      (fun n => (hcU n).continuous) (fun n => poissonPotential_one α (P n))
      (fun n x hx => by rw [Real.norm_of_nonneg (hU n x hx).1]; exact (hU n x hx).2)
      hm0 (q := fun _ _ => 1) (fun _ => aestronglyMeasurable_const)
      (integrable_const (1 : ℝ)) (ae_of_all _ fun _ _ => by simp)
  have hV_zero : Tendsto (fun n => ∫ ω, V n (X n ω) ∂μ) atTop (𝓝 0) := by
    simpa only [one_mul] using tendsto_integral_after_absorption h habs
      (fun n => (contDiff_poissonPotential (hcQ n)).continuous)
      (fun n => poissonPotential_one α (Q n))
      (fun n x hx => by rw [Real.norm_of_nonneg (hV n x hx).1]; exact (hV n x hx).2)
      (mul_nonneg hm0 hm0) (q := fun _ _ => 1) (fun _ => aestronglyMeasurable_const)
      (integrable_const (1 : ℝ)) (ae_of_all _ fun _ _ => by simp)
  have hAU_zero : Tendsto (fun n => ∫ ω, A n ω * U n (X n ω) ∂μ) atTop (𝓝 0) :=
    tendsto_integral_after_absorption h habs
      (fun n => (hcU n).continuous) (fun n => poissonPotential_one α (P n))
      (fun n x hx => by rw [Real.norm_of_nonneg (hU n x hx).1]; exact (hU n x hx).2)
      hm0 (fun n => (hA n).1) hiT hT_bound
  have hEA : Tendsto (fun n => ∫ ω, A n ω ∂μ) atTop (𝓝 m) := by
    simp_rw [hAE]
    simpa only [greenMeanFrom_zero, sub_zero] using
      (tendsto_poissonPotential_occupationPolynomial (α := α) h0).sub hU_zero
  have hmean : (∫ ω, T ω ∂μ) = m := tendsto_nhds_unique
    (integral_tendsto_of_tendsto_of_monotone hA hiT (ae_of_all _ hAm) hlim) hEA
  have hEB : Tendsto (fun n => ∫ ω, B n ω ∂μ) atTop
      (𝓝 (∫ y in Ioo (0 : ℝ) 1, sweepGreen α 1 0 y * greenMeanFrom α y)) := by
    simp_rw [hBE]
    simpa only [sub_zero] using (tendsto_poissonPotential_product α).sub hV_zero
  have hA2E (n : ℕ) : (∫ ω, A n ω ^ 2 ∂μ) =
      2 * ((∫ ω, B n ω ∂μ) - ∫ ω, A n ω * U n (X n ω) ∂μ) := by
    simpa only [A, B, Q, P, occupationCost, mul_assoc] using
      integral_occupation_sq h (contDiff_occupationPolynomial n) (U n) rfl (occupationCost n)
        rfl (fun _ hx => occupationCost_bounds n hx) (hU n) n
  have hA2 (n : ℕ) : Integrable (fun ω => A n ω ^ 2) μ := by
    simp only [pow_two]
    exact (hA n).mul_bdd (hA n).1 (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hA0 n ω)]
      exact occupation_le_time h (continuous_occupationCost n)
        (fun _ hx => (occupationCost_bounds n hx).2) n ω)
  have hA2m : ∀ᵐ ω ∂μ, Monotone (fun n => A n ω ^ 2) := ae_of_all _ fun ω i j hij =>
    pow_le_pow_left₀ (hA0 i ω) (hAm ω hij) _
  have hA2lim : ∀ᵐ ω ∂μ, Tendsto (fun n => A n ω ^ 2) atTop (𝓝 (T ω ^ 2)) :=
    hlim.mono fun _ hω => hω.pow 2
  have hiT2 : Integrable (fun ω => T ω ^ 2) μ := by
    refine integrable_of_monotone_integrals_le hA2 (fun _ => ae_of_all _ fun _ => sq_nonneg _)
      hA2m (C := 2 * (m * m)) ?_ (ae_of_all _ fun _ => sq_nonneg _) hA2lim
    intro n
    rw [hA2E]
    have hn : 0 ≤ ∫ ω, A n ω * U n (X n ω) ∂μ :=
      integral_nonneg fun ω => mul_nonneg (hA0 n ω) (hU n _ (h.1 _ _)).1
    linarith [hBb n]
  have hsecond : Tendsto (fun n => ∫ ω, A n ω ^ 2 ∂μ) atTop
      (𝓝 (2 * ∫ y in Ioo (0 : ℝ) 1, sweepGreen α 1 0 y * greenMeanFrom α y)) := by
    simp_rw [hA2E]
    simpa only [sub_zero] using tendsto_const_nhds.mul (hEB.sub hAU_zero) (a := 2)
  exact ⟨(memLp_two_iff_integrable_sq hiT.1).2 hiT2, hmean,
    tendsto_nhds_unique (integral_tendsto_of_tendsto_of_monotone hA2 hiT2 hA2m hA2lim) hsecond⟩

/-! ### The variance as an integral over the lower triangle -/

private theorem variance_green_identity (α : ℝ) :
    2 * (∫ x in Ioo (0 : ℝ) 1, sweepGreen α 1 0 x * greenMeanFrom α x) -
      (sweepMeanTime α 1) ^ 2 = sweepTimeVariance α 1 := by
  obtain ⟨K, hK, he⟩ := exists_continuous_sweepGreen_atZero α
  let L (x : ℝ) := ∫ y in x..1, K y
  let m := sweepMeanTime α 1
  have hm : ∫ y in (0 : ℝ)..1, K y = m := by
    simp only [m, sweepMeanTime, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo (fun _ hy => he hy)
  have hL (x : ℝ) : L x = m - ∫ y in (0 : ℝ)..x, K y := by
    rw [← hm, ← intervalIntegral.integral_add_adjacent_intervals
      (hK.intervalIntegrable 0 x) (hK.intervalIntegrable x 1)]
    ring
  have hcL : Continuous L := by
    rw [funext hL]
    exact continuous_const.sub (continuous_primitive hK)
  have htail (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      greenMeanFrom α x - L x = ∫ y in (0 : ℝ)..x, sweepGreen α 1 x y := by
    let A := Ioc (0 : ℝ) x
    let B := Ioo x 1
    have hA : A ⊆ Ioo (0 : ℝ) 1 := fun _ hy => ⟨hy.1, hy.2.trans_lt hx.2⟩
    have hB : B ⊆ Ioo (0 : ℝ) 1 := fun _ hy => ⟨hx.1.trans hy.1, hy.2⟩
    have hdis : Disjoint A B := Set.disjoint_left.2 fun _ hy hz => not_lt_of_ge hy.2 hz.1
    have hu : A ∪ B = Ioo (0 : ℝ) 1 := by
      ext y
      simp only [A, B, mem_union, mem_Ioc, mem_Ioo]
      grind
    have hi := integrableOn_sweepGreen_dominant (α := α) ⟨hx.1.le, hx.2.le⟩
    have hBg : (∫ y in B, sweepGreen α 1 x y) = L x := by
      change (∫ y in Ioo x 1, sweepGreen α 1 x y) = ∫ y in x..1, K y
      rw [intervalIntegral.integral_of_le hx.2.le, integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro y hy
      have hxy : sweepGreen α 1 x y = sweepGreen α 1 0 y := by
        simp only [sweepGreen, ite_eq_left hy.1.le, ite_eq_left (hx.1.trans hy.1).le]
      exact hxy.trans (he (hB hy)).symm
    rw [greenMeanFrom, ← hu, setIntegral_union hdis measurableSet_Ioo
      (hi.mono_set hA) (hi.mono_set hB), hBg, intervalIntegral.integral_of_le hx.1.le]
    exact add_sub_cancel_right _ _
  let ν := volume.restrict (Ioo (0 : ℝ) 1)
  have hiG : Integrable (sweepGreen α 1 0) ν := integrableOn_sweepGreen_atZero α
  have hiMain : Integrable (fun x => sweepGreen α 1 0 x * greenMeanFrom α x) ν := by
    refine hiG.mul_bdd (c := m) (measurable_greenMeanFrom α).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx' := greenMeanFrom_bounds (α := α) ⟨hx.1.le, hx.2.le⟩
    rw [Real.norm_of_nonneg hx'.1]
    exact hx'.2
  have hiTail : Integrable (fun x => sweepGreen α 1 0 x * L x) ν := by
    have hi : Integrable (fun x => K x * L x) ν :=
      ((hK.mul hcL).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
    refine hi.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [he hx]
  have hcalc :
      2 * (∫ x in Ioo (0 : ℝ) 1, sweepGreen α 1 0 x * L x) = m ^ 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hEq : (∫ x in (0 : ℝ)..1, sweepGreen α 1 0 x * L x) =
        ∫ x in (0 : ℝ)..1, K x * L x := by
      simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      change sweepGreen α 1 0 x * L x = K x * L x
      rw [he hx]
    rw [hEq]
    simp_rw [hL, mul_sub]
    have hi₁ : IntervalIntegrable (fun x => K x * m) volume 0 1 :=
      (hK.mul continuous_const).intervalIntegrable 0 1
    have hi₂ : IntervalIntegrable (fun x => K x * (∫ y in (0 : ℝ)..x, K y)) volume 0 1 :=
      (hK.mul (continuous_primitive hK)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub hi₁ hi₂, intervalIntegral.integral_mul_const, hm]
    have hsq := two_mul_integral_mul_primitive hK 1
    rw [hm] at hsq
    nlinarith only [hsq]
  have hsplit : sweepTimeVariance α 1 =
      2 * ∫ x in Ioo (0 : ℝ) 1, sweepGreen α 1 0 x * (greenMeanFrom α x - L x) := by
    rw [sweepTimeVariance, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    change (∫ y in (0 : ℝ)..x, sweepGreen α 1 0 x * sweepGreen α 1 x y) =
      sweepGreen α 1 0 x * (greenMeanFrom α x - L x)
    rw [htail x hx, intervalIntegral.integral_const_mul]
  change _ - m ^ 2 = _
  rw [hsplit, ← hcalc]
  simp_rw [mul_sub]
  rw [integral_sub hiMain hiTail]
  ring

private theorem fixationTime_dominant_moments [IsProbabilityMeasure μ]
    (h : IsWrightFisherDriftSolution (conditionedSweepDrift α 1) ℱ μ X)
    (hzero : ∀ᵐ ω ∂μ, X 0 ω = 0) :
    (∫ ω, (fixationTime X ω : ℝ) ∂μ) = sweepMeanTime α 1 ∧
      variance (fun ω => (fixationTime X ω : ℝ)) μ = sweepTimeVariance α 1 := by
  obtain ⟨hLp, hmean, hsecond⟩ := fixationTime_raw_moments h hzero
  refine ⟨hmean, ?_⟩
  rw [variance_eq_sub hLp, hmean]
  simp only [Pi.pow_apply]
  rw [hsecond, variance_green_identity]

end Occupation

end Helpers

/-- **Length of a dominant sweep.** Let `h = 1`. For every sample space `Ω` and every family of
filtrations `ℱ_α`, probability measures `μ_α` and processes `X_α` such that, for every `α > 0`,
`X_α` solves the martingale problem for `conditionedSweepDrift α 1` with `X_α 0 = 0` almost
surely, the fixation times `T*_α = fixationTime X_α` satisfy, as `α → ∞`,

`E[T*_α] - π^{3/2} / (2 √α) ~ 3 log α / (2α)`,

and there is `c''' > 0` with `V[T*_α] ~ c''' / α`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Theorem 3, item 2, equation (4.3) (not read; unverified). -/
public theorem fixationTime_dominant (Ω : Type) [mΩ : MeasurableSpace Ω]
    (ℱ : ℝ → Filtration ℝ≥0 mΩ) (μ : ℝ → Measure Ω) (hμ : ∀ α, IsProbabilityMeasure (μ α))
    (X : ℝ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ α, 0 < α → IsWrightFisherDriftSolution (conditionedSweepDrift α 1) (ℱ α) (μ α) (X α))
    (hX0 : ∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0) :
    ((fun α => ∫ ω, (fixationTime (X α) ω : ℝ) ∂μ α - π ^ ((3 : ℝ) / 2) / (2 * √α))
        ~[atTop] fun α => 3 * log α / (2 * α)) ∧
      ∃ c : ℝ, 0 < c ∧
        (fun α => variance (fun ω => (fixationTime (X α) ω : ℝ)) (μ α)) ~[atTop] fun α => c / α
    := by
  constructor
  · apply sweepMeanTime_dominant_isEquivalent.congr_left
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    let _ := hμ α
    have hm := (fixationTime_dominant_moments (hX α hα) (hX0 α hα)).1
    rw [hm]
  · obtain ⟨c, hc, hv⟩ := sweepTimeVariance_dominant_isEquivalent
    refine ⟨c, hc, hv.congr_left ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    let _ := hμ α
    exact (fixationTime_dominant_moments (hX α hα) (hX0 α hα)).2.symm

end WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted
