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
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean explosion time of the diffusion conditioned to explode

`explosionTime_mean` gives integrability and the mean explosion time for the
conditioned diffusion started at zero.

## References

* G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf,
  *Selective sweeps for recessive alleles and for other modes of dominance*
  (Lemma 6.3, equation (6.8)), arXiv:1005.5536 (not read; unverified).
-/

@[expose] public section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted

open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepMeanExplosionTimeEq
open MathlibExt.Biology.PopulationGenetics.Diffusion (diffusionGenerator)

section Helpers

/-! ### The equation for the derivative of the mean remaining lifetime -/

private noncomputable def scaleRatio (x : ℝ) : ℝ :=
  ∫ r in Icc (0 : ℝ) 1, exp (-(x * r) ^ 2)

private noncomputable def weight (x : ℝ) : ℝ :=
  exp (x ^ 2) * scaleRatio x ^ 2

/-- The negative derivative of the mean remaining lifetime, written without a
singularity at zero. -/
private noncomputable def slope (x : ℝ) : ℝ :=
  (2 * ∫ r in Icc (0 : ℝ) 1, r * weight (x * r)) / weight x

private theorem scaleRatio_bounds (x : ℝ) :
    0 < scaleRatio x ∧ scaleRatio x ≤ 1 := by
  unfold scaleRatio
  have hcont : Continuous (fun r : ℝ => exp (-(x * r) ^ 2)) := by fun_prop
  have hint := hcont.integrableOn_Icc (μ := volume) (a := (0 : ℝ)) (b := 1)
  have hmin : exp (-x ^ 2) ≤ ∫ r in Icc (0 : ℝ) 1, exp (-(x * r) ^ 2) := by
    calc
      _ = ∫ _r in Icc (0 : ℝ) 1, exp (-x ^ 2) := by simp
      _ ≤ _ := by
        apply setIntegral_mono_on (integrableOn_const (by simp)) hint measurableSet_Icc
        intro r hr
        apply exp_le_exp.2
        rw [mul_pow]
        have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
        nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 hr2)]
  refine ⟨(exp_pos _).trans_le hmin, ?_⟩
  calc
    _ ≤ ∫ _r in Icc (0 : ℝ) 1, (1 : ℝ) := by
      apply setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Icc
      intro r _
      exact exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _))
    _ = 1 := by simp

private theorem weight_pos (x : ℝ) : 0 < weight x :=
  mul_pos (exp_pos _) (pow_pos (scaleRatio_bounds x).1 _)

private theorem contDiff_scaleRatio : ContDiff ℝ 1 scaleRatio := by
  exact ContDiff.parametric_integral isCompact_Icc Subset.rfl (by simp) (by fun_prop)

private theorem contDiff_weight : ContDiff ℝ 1 weight := by
  unfold weight
  have := contDiff_scaleRatio
  fun_prop

private theorem contDiff_slope : ContDiff ℝ 1 slope := by
  unfold slope
  have hw := contDiff_weight
  have h : ContDiff ℝ 1 (fun x : ℝ => ∫ r in Icc (0 : ℝ) 1, r * weight (x * r)) :=
    ContDiff.parametric_integral isCompact_Icc Subset.rfl (by simp) (by fun_prop)
  exact (contDiff_const.mul h).div hw fun x => (weight_pos x).ne'

private theorem scale_eq (x : ℝ) : explosionScale x = x * scaleRatio x := by
  rw [scaleRatio, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simpa [explosionScale] using
    (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun t : ℝ => exp (-t ^ 2)) x).symm

private theorem hasDerivAt_scale (x : ℝ) :
    HasDerivAt explosionScale (exp (-x ^ 2)) x :=
  ((by fun_prop : Continuous (fun x : ℝ => exp (-x ^ 2))).integral_hasStrictDerivAt 0 x).hasDerivAt

private theorem scale_pos {x : ℝ} (hx : 0 < x) : 0 < explosionScale x := by
  rw [scale_eq]
  exact mul_pos hx (scaleRatio_bounds x).1

private noncomputable def factor (x : ℝ) : ℝ := exp (x ^ 2) * explosionScale x ^ 2

private theorem factor_eq (x : ℝ) : factor x = x ^ 2 * weight x := by
  rw [factor, scale_eq, weight, mul_pow]
  ring

private theorem factor_pos {x : ℝ} (hx : 0 < x) : 0 < factor x := by
  rw [factor_eq]
  exact mul_pos (sq_pos_of_pos hx) (weight_pos x)

private theorem factor_zero : factor 0 = 0 := by simp [factor_eq]

private theorem slope_zero : slope 0 = 1 := by
  have hr : scaleRatio 0 = 1 := by simp [scaleRatio]
  simp only [slope, zero_mul, weight, hr, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, exp_zero, one_pow, mul_one, div_one]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

private theorem slope_eq {x : ℝ} (hx : x ≠ 0) :
    slope x = (∫ t in (0 : ℝ)..x, 2 * (t * weight t)) / factor x := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun t : ℝ => 2 * (t * weight t)) x
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at h
  have he : (fun r : ℝ => 2 * (x * r * weight (x * r))) =
      fun r => (2 * x) * (r * weight (x * r)) := by
    ext r
    ring
  rw [he, integral_const_mul] at h
  rw [slope, ← h, factor_eq]
  set I := ∫ r in Icc (0 : ℝ) 1, r * weight (x * r)
  field_simp [(weight_pos x).ne']

private theorem factor_deriv (x : ℝ) :
    HasDerivAt factor
      (2 * (x * factor x + exp (x ^ 2) * explosionScale x * exp (-x ^ 2))) x := by
  convert (((hasDerivAt_id' x).pow 2).exp.mul ((hasDerivAt_scale x).pow 2)) using 1
  · rfl
  · simp only [Pi.pow_apply, factor]
    ring

private theorem slope_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt slope ((2 * (x * weight x) -
      2 * (x * factor x + exp (x ^ 2) * explosionScale x * exp (-x ^ 2)) * slope x) /
      factor x) x := by
  have hcont : Continuous (fun t : ℝ => 2 * (t * weight t)) := by
    have := contDiff_weight.continuous
    fun_prop
  have hn := (hcont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hd := hn.div (factor_deriv x) (factor_pos hx).ne'
  refine HasDerivAt.congr_of_eventuallyEq (f := fun y =>
    (∫ t in (0 : ℝ)..y, 2 * (t * weight t)) / factor y) ?_ ?_
  · have h := slope_eq hx.ne'
    have he := (eq_div_iff (factor_pos hx).ne').1 h
    convert hd using 1
    rw [← he]
    field_simp [(factor_pos hx).ne']
  · filter_upwards [eventually_ne_nhds hx.ne'] with y hy
    exact slope_eq hy

private theorem slope_equation {x : ℝ} (hx : 0 ≤ x) :
    x / 2 * deriv slope x + explosionDrift x * slope x = 1 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [explosionDrift, slope_zero]
  rw [(slope_deriv hx).deriv, explosionDrift, ite_eq_right hx.ne']
  have hs := (scale_pos hx).ne'
  rw [show exp (x ^ 2) * explosionScale x * exp (-x ^ 2) = explosionScale x by
    rw [mul_right_comm, ← exp_add, add_neg_cancel, exp_zero, one_mul]]
  have he : factor x = exp (x ^ 2) * explosionScale x ^ 2 := rfl
  have hfw := factor_eq x
  field_simp [(factor_pos hx).ne', hs]
  have hexp : exp (-x ^ 2) * factor x = explosionScale x ^ 2 := by
    rw [he, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  linear_combination -explosionScale x * hfw + (x * slope x) * hexp

private theorem slope_bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ slope x ∧ slope x ≤ 1 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [slope_zero]
  rw [slope_eq hx.ne']
  have hnum (t : ℝ) (ht : t ∈ Icc 0 x) : 0 ≤ 2 * (t * weight t) :=
    mul_nonneg (by norm_num) (mul_nonneg ht.1 (weight_pos t).le)
  refine ⟨div_nonneg (intervalIntegral.integral_nonneg hx.le hnum) (factor_pos hx).le, ?_⟩
  apply (div_le_iff₀ (factor_pos hx)).2
  rw [one_mul]
  let d (t : ℝ) := 2 * (t * factor t + exp (t ^ 2) * explosionScale t * exp (-t ^ 2))
  have hd : Continuous d := by
    have hs := fun t => (hasDerivAt_scale t).continuousAt
    have hs' := continuous_iff_continuousAt.2 hs
    unfold d factor
    fun_prop
  have hn : Continuous (fun t : ℝ => 2 * (t * weight t)) := by
    have := contDiff_weight.continuous
    fun_prop
  calc
    _ ≤ ∫ t in (0 : ℝ)..x, d t := by
      apply intervalIntegral.integral_mono_on hx.le (hn.intervalIntegrable ..)
        (hd.intervalIntegrable ..)
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have hS := scaleRatio_bounds t
      have hexp : 1 - t ^ 2 ≤ exp (-t ^ 2) := by linarith [Real.add_one_le_exp (-t ^ 2)]
      have hsum : 1 ≤ t ^ 2 + exp (-t ^ 2) := by linarith
      have hres : scaleRatio t ≤ t ^ 2 * scaleRatio t + exp (-t ^ 2) := by
        have h := mul_le_mul_of_nonneg_right hsum hS.1.le
        nlinarith [mul_le_mul_of_nonneg_left hS.2 (exp_pos (-t ^ 2)).le]
      dsimp [d]
      rw [factor_eq, scale_eq, weight]
      nlinarith [mul_le_mul_of_nonneg_left hres
        (mul_nonneg (by positivity) hS.1.le : 0 ≤ 2 * t * exp (t ^ 2) * scaleRatio t)]
    _ = factor x := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => factor_deriv t)
        (hd.intervalIntegrable ..), factor_zero, sub_zero]

/-! ### Evaluation of the integral of the derivative -/

private theorem inv_factor_tail {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x => (factor x)⁻¹) (Ioi t) ∧
      (∫ x in Ioi t, (factor x)⁻¹) = (explosionScale t)⁻¹ - (√π / 2)⁻¹ := by
  have hderiv (x : ℝ) (hx : x ∈ Ici t) :
      HasDerivAt (fun x => -(explosionScale x)⁻¹) (factor x)⁻¹ x := by
    convert ((hasDerivAt_scale x).inv (scale_pos (ht.trans_le hx)).ne').neg using 1
    simp [factor, mul_inv_rev, ← exp_neg, div_eq_mul_inv, mul_comm]
  have hnonneg (x : ℝ) (hx : x ∈ Ioi t) : 0 ≤ (factor x)⁻¹ :=
    inv_nonneg.2 (factor_pos (ht.trans hx)).le
  have hπ : 0 < √π / 2 := div_pos (sqrt_pos.2 pi_pos) (by norm_num)
  have hlim := (tendsto_explosionScale.inv₀ hπ.ne').neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim, sub_neg_eq_add, add_comm,
    ← sub_eq_add_neg]

private theorem gaussian_tail {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in Ioi t, exp (-x ^ 2)) = √π / 2 - explosionScale t := by
  have hG : Integrable (fun x : ℝ => exp (-x ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have h := intervalIntegral.integral_Ioi_sub_Ioi hG.integrableOn ht
  have hval : (∫ x in Ioi (0 : ℝ), exp (-x ^ 2)) = √π / 2 := by
    simpa using integral_gaussian_Ioi 1
  rw [hval] at h
  change √π / 2 - _ = explosionScale t at h
  linarith

private theorem integrable_slope :
    IntegrableOn slope (Ioi 0) ∧ (∫ x in Ioi 0, slope x) = meanExplosionTime := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let k : ℝ × ℝ → ℝ := fun p =>
    (Ioi p.1).indicator (fun x => 2 * (p.1 * weight p.1) * (factor x)⁻¹) p.2
  have hS : Continuous explosionScale :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_scale t).continuousAt
  have hW := contDiff_weight.continuous
  have hF : Continuous factor := by
    unfold factor
    fun_prop
  have hk : Measurable k := by
    have he : k = {p : ℝ × ℝ | p.1 < p.2}.indicator
        (fun p => 2 * (p.1 * weight p.1) * (factor p.2)⁻¹) := by
      ext p
      by_cases hp : p.1 < p.2 <;> simp [k, hp]
    rw [he]
    exact (by fun_prop : Measurable
      (fun p : ℝ × ℝ => 2 * (p.1 * weight p.1) * (factor p.2)⁻¹)).indicator
      (measurableSet_lt measurable_fst measurable_snd)
  have hk_int (t : ℝ) (ht : 0 < t) : Integrable (fun x => k (t, x)) ν := by
    change IntegrableOn ((Ioi t).indicator
      (fun x => 2 * (t * weight t) * (factor x)⁻¹)) (Ioi 0)
    rw [integrableOn_indicator_iff (measurableSet_Ioi (a := t)).nullMeasurableSet,
      inter_eq_left.2 (Ioi_subset_Ioi ht.le)]
    exact (inv_factor_tail ht).1.const_mul _
  have hk_nonneg (t x : ℝ) (ht : 0 < t) : 0 ≤ k (t, x) := by
    by_cases hx : t < x
    · simp only [k, indicator_of_mem (show x ∈ Ioi t from hx)]
      exact mul_nonneg (by positivity [weight_pos t]) (inv_nonneg.2 (factor_pos (ht.trans hx)).le)
    · simp [k, hx]
  have hk_left (t : ℝ) (ht : 0 < t) : (∫ x, k (t, x) ∂ν) = explosionGreen 0 t := by
    change (∫ x in Ioi 0, (Ioi t).indicator
      (fun x => 2 * (t * weight t) * (factor x)⁻¹) x) = _
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.2 (Ioi_subset_Ioi ht.le), integral_const_mul, (inv_factor_tail ht).2,
      explosionGreen, ite_eq_left ht.le, gaussian_tail ht.le]
    have hs := (scale_pos ht).ne'
    have hp := (sqrt_pos.2 pi_pos).ne'
    have he : exp (t ^ 2) * exp (-t ^ 2) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have hfw := factor_eq t
    rw [factor] at hfw
    field_simp [hs, hp, ht.ne']
    linear_combination 4 * (√π - 2 * explosionScale t) *
      ((explosionScale t) ^ 2 * he - exp (-t ^ 2) * hfw)
  have hmean : 0 < meanExplosionTime := by
    rw [meanExplosionTime_eq]
    exact div_pos (mul_pos (by norm_num)
      (lt_of_lt_of_le (by norm_num) catalanConstant_mem_Icc.1)) (sqrt_pos.2 pi_pos)
  have hg : Integrable (explosionGreen 0) ν := by
    by_contra h
    exact hmean.ne' (integral_undef h)
  have hprod : Integrable k (ν.prod ν) := by
    apply (integrable_prod_iff hk.aestronglyMeasurable).2
    constructor
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi]
        with t ht
      exact hk_int t ht
    · refine hg.congr ?_
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi]
        with t ht
      rw [← hk_left t ht]
      exact integral_congr_ae (ae_of_all _ fun x => ((Real.norm_eq_abs _).trans
        (abs_of_nonneg (hk_nonneg t x ht))).symm)
  have hk_right (x : ℝ) (hx : 0 < x) : (∫ t, k (t, x) ∂ν) = slope x := by
    have he : (fun t => k (t, x)) = (Iio x).indicator
        (fun t => (factor x)⁻¹ * (2 * (t * weight t))) := by
      ext t
      by_cases htx : t < x <;> simp [k, htx, mul_comm]
    rw [he, integral_indicator measurableSet_Iio]
    change (∫ t, _ ∂(volume.restrict (Ioi 0)).restrict (Iio x)) = _
    rw [Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le,
      slope_eq hx.ne', div_eq_mul_inv, mul_comm]
  have hl : (fun t => ∫ x, k (t, x) ∂ν) =ᵐ[ν] explosionGreen 0 := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with t ht
    exact hk_left t ht
  have hr : (fun x => ∫ t, k (t, x) ∂ν) =ᵐ[ν] slope := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with x hx
    exact hk_right x hx
  refine ⟨hprod.swap.integral_prod_left.congr hr, ?_⟩
  calc
    (∫ x, slope x ∂ν) = ∫ x, ∫ t, k (t, x) ∂ν ∂ν := integral_congr_ae hr.symm
    _ = ∫ t, ∫ x, k (t, x) ∂ν ∂ν := (integral_integral_swap hprod).symm
    _ = meanExplosionTime := integral_congr_ae hl

/-! ### Compactly supported test functions -/

private noncomputable def bump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : ℝ) :=
  ⟨r, 2 * r, hr, by linarith⟩

private theorem bump_scale {r : ℝ} (hr : 0 < r) (x : ℝ) :
    bump r hr x = bump 1 one_pos (x / r) := by
  simp only [ContDiffBump.apply, bump, sub_zero, smul_eq_mul, mul_one, inv_one, one_mul]
  congr 1
  · field_simp
  · exact inv_mul_eq_div _ _

private theorem bump_one {r x : ℝ} (hr : 0 < r) (hx : |x| < r) :
    (bump r hr : ℝ → ℝ) =ᶠ[𝓝 x] 1 :=
  (bump r hr).eventuallyEq_one_of_mem_ball (by simpa [Metric.mem_ball, Real.dist_eq, bump] using hx)

private theorem bump_zero {r x : ℝ} (hr : 0 < r) (hx : 2 * r ≤ x) : bump r hr x = 0 :=
  (bump r hr).zero_of_le_dist (by
    simpa [bump, Real.dist_eq, abs_of_nonneg (show 0 ≤ x by linarith)] using hx)

private theorem exists_bump_deriv_bound : ∃ B : ℝ, 0 ≤ B ∧
    ∀ x, ‖deriv (bump 1 one_pos : ℝ → ℝ) x‖ ≤ B := by
  let f : ℝ → ℝ := deriv (bump 1 one_pos : ℝ → ℝ)
  have hc : Continuous f := (bump 1 one_pos).contDiff.continuous_deriv (n := 1) le_rfl
  have hs : HasCompactSupport f := (bump 1 one_pos).hasCompactSupport.deriv
  obtain ⟨B, hB⟩ := hs.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 B, le_max_left _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hB x hx).trans (le_max_right _ _)
  · simp [image_eq_zero_of_notMem_tsupport hx, f]

private noncomputable def primitive {r : ℝ} (hr : 0 < r) (x : ℝ) : ℝ :=
  ∫ s in x..(2 * r), bump r hr s * slope s

private noncomputable def test {r : ℝ} (hr : 0 < r) (x : ℝ) : ℝ :=
  bump (3 * r) (by positivity) x * primitive hr x

private theorem hasDerivAt_primitive {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (primitive hr) (-(bump r hr x * slope x)) x := by
  have hc := (bump r hr).contDiff.continuous (n := 1) |>.mul contDiff_slope.continuous
  convert (hc.integral_hasStrictDerivAt (2 * r) x).hasDerivAt.neg using 1
  ext y
  exact intervalIntegral.integral_symm (2 * r) y

private theorem contDiff_test {r : ℝ} (hr : 0 < r) : ContDiff ℝ 2 (test hr) := by
  refine (bump (3 * r) (by positivity)).contDiff.mul ?_
  apply (contDiff_succ_iff_deriv (n := 1)).2
  refine ⟨fun x => (hasDerivAt_primitive hr x).differentiableAt, by simp, ?_⟩
  rw [show deriv (primitive hr) = -((bump r hr : ℝ → ℝ) * slope) from
    funext fun x => (hasDerivAt_primitive hr x).deriv]
  exact ((bump r hr).contDiff.mul contDiff_slope).neg

private theorem compactSupport_test {r : ℝ} (hr : 0 < r) : HasCompactSupport (test hr) :=
  (bump (3 * r) (by positivity)).hasCompactSupport.mul_right

private theorem primitive_zero {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 2 * r ≤ x) :
    primitive hr x = 0 := by
  rw [primitive, intervalIntegral.integral_symm (2 * r) x]
  refine neg_eq_zero.mpr ((intervalIntegral.integral_congr fun s hs => ?_).trans
    intervalIntegral.integral_zero)
  rw [uIcc_of_le hx] at hs
  simp [bump_zero hr hs.1]

private theorem test_eventuallyEq_primitive {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    test hr =ᶠ[𝓝 x] primitive hr := by
  by_cases h : x < 3 * r
  · filter_upwards [bump_one (show 0 < 3 * r by positivity) (by rwa [abs_of_nonneg hx])]
      with z hz
    change bump (3 * r) (by positivity) z = 1 at hz
    simp [test, hz]
  · have hx' : 2 * r < x := by linarith
    filter_upwards [lt_mem_nhds hx'] with z hz
    simp [test, primitive_zero hr hz.le]

private theorem test_eq_integral {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    test hr x = ∫ s in Ioi x, bump r hr s * slope s := by
  rw [(test_eventuallyEq_primitive hr hx).eq_of_nhds]
  have he : (fun s => bump r hr s * slope s) =
      (Iic (2 * r)).indicator (fun s => bump r hr s * slope s) := by
    ext s
    by_cases hs : s ≤ 2 * r
    · simp [hs]
    · simp [hs, bump_zero hr (le_of_not_ge hs)]
  by_cases h : 2 * r ≤ x
  · rw [primitive_zero hr h]
    exact (setIntegral_eq_zero_of_forall_eq_zero fun s hs => by
      simp [bump_zero hr (h.trans hs.le)]).symm
  · rw [primitive, intervalIntegral.integral_of_le (le_of_not_ge h)]
    conv_rhs => rw [he, integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic]
    rw [Iic_inter_Ioi]

private theorem test_bounds {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    0 ≤ test hr x ∧ test hr x ≤ meanExplosionTime := by
  rw [test_eq_integral hr hx, ← integrable_slope.2]
  have hv : ∀ s ∈ Ioi x, 0 ≤ bump r hr s * slope s := fun s hs =>
    mul_nonneg (bump r hr).nonneg (slope_bounds (hx.trans (mem_Ioi.1 hs).le)).1
  refine ⟨setIntegral_nonneg measurableSet_Ioi hv, ?_⟩
  have hint := integrable_slope.1.mono_set (Ioi_subset_Ioi hx)
  calc
    _ ≤ ∫ s in Ioi x, slope s := by
      have hInt : IntegrableOn (fun s => bump r hr s * slope s) (Ioi x) := by
        apply hint.mono' (((bump r hr).contDiff.continuous (n := 1)).mul
          contDiff_slope.continuous).aestronglyMeasurable
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        change ‖bump r hr s * slope s‖ ≤ slope s
        rw [Real.norm_of_nonneg (hv s hs)]
        exact mul_le_of_le_one_left (slope_bounds (hx.trans hs.le)).1 (bump r hr).le_one
      exact setIntegral_mono_on hInt hint measurableSet_Ioi fun s hs =>
        mul_le_of_le_one_left (slope_bounds (hx.trans (mem_Ioi.1 hs).le)).1 (bump r hr).le_one
    _ ≤ _ := setIntegral_mono_set integrable_slope.1
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using
        (slope_bounds (mem_Ioi.1 hs).le).1)
      (ae_of_all _ fun _ hs => Ioi_subset_Ioi hx hs)

private theorem generator_test {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    diffusionGenerator explosionDrift (fun y => y) (test hr) x =
      -bump r hr x - x / 2 * deriv (bump r hr : ℝ → ℝ) x * slope x := by
  have he := test_eventuallyEq_primitive hr hx
  unfold diffusionGenerator
  rw [he.deriv_eq, he.deriv.deriv_eq]
  rw [show deriv (primitive hr) = -((bump r hr : ℝ → ℝ) * slope) from
    funext fun z => (hasDerivAt_primitive hr z).deriv]
  rw [deriv.neg, deriv_mul ((bump r hr).contDiff.differentiable (n := 1) one_ne_zero x)
    (contDiff_slope.differentiable one_ne_zero x)]
  simp only [Pi.neg_apply, Pi.mul_apply]
  linear_combination -(bump r hr x) * slope_equation hx

private theorem generator_test_bound {r : ℝ} (hr : 0 < r) {B : ℝ} (hB : 0 ≤ B)
    (hderiv : ∀ x, ‖deriv (bump 1 one_pos : ℝ → ℝ) x‖ ≤ B) {x : ℝ} (hx : 0 ≤ x) :
    ‖diffusionGenerator explosionDrift (fun y => y) (test hr) x‖ ≤ 1 + B := by
  rw [generator_test hr hx]
  by_cases h : 2 * r < x
  · have hh : (bump r hr : ℝ → ℝ) =ᶠ[𝓝 x] 0 := by
      filter_upwards [lt_mem_nhds h] with y hy
      exact bump_zero hr hy.le
    rw [hh.eq_of_nhds, hh.deriv_eq]
    simpa using add_nonneg zero_le_one hB
  · have hd : HasDerivAt (bump r hr : ℝ → ℝ)
        (deriv (bump 1 one_pos : ℝ → ℝ) (x / r) / r) x := by
      have hb := (bump 1 one_pos).contDiff.differentiable (n := 1) one_ne_zero (x / r)
      rw [show (bump r hr : ℝ → ℝ) = fun y => bump 1 one_pos (y / r) from
        funext (bump_scale hr)]
      simpa only [Function.comp_def, smul_eq_mul, div_eq_mul_inv, one_mul, mul_one, mul_comm] using
        hb.hasDerivAt.scomp x ((hasDerivAt_id' x).div_const r)
    rw [hd.deriv]
    have hnorm : ‖x / 2 * (deriv (bump 1 one_pos : ℝ → ℝ) (x / r) / r) * slope x‖ ≤ B := by
      rw [show x / 2 * (deriv (bump 1 one_pos : ℝ → ℝ) (x / r) / r) * slope x =
          (x / (2 * r)) * deriv (bump 1 one_pos : ℝ → ℝ) (x / r) * slope x by ring,
        norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ x / (2 * r)),
        Real.norm_of_nonneg (slope_bounds hx).1]
      calc
        _ ≤ (x / (2 * r)) * B * 1 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hderiv _) (by positivity))
            (slope_bounds hx).2 (slope_bounds hx).1 (by positivity)
        _ ≤ B := by
          rw [mul_one]
          exact mul_le_of_le_one_left hB ((div_le_one (by positivity)).2 (le_of_not_gt h))
    exact (norm_sub_le _ _).trans (add_le_add
      (by simpa [Real.norm_of_nonneg (bump r hr).nonneg] using (bump r hr).le_one (x := x))
      hnorm)

private noncomputable def radius (n : ℕ) : ℝ := (n : ℝ) + 1

private theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

private theorem eventually_lt_radius (x : ℝ) : ∀ᶠ n in atTop, x < radius n := by
  filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
  exact ((Nat.le_ceil x).trans (Nat.cast_le.2 hn)).trans_lt (by simp [radius])

private noncomputable def potential (x : ℝ≥0∞) : ℝ :=
  extendTest (fun y => ∫ s in Ioi y, slope s) x

private theorem tendsto_test (x : ℝ≥0∞) :
    Tendsto (fun n => extendTest (test (radius_pos n)) x) atTop (𝓝 (potential x)) := by
  by_cases hx : x = ⊤
  · simp [hx, potential, extendTest]
  simp only [potential, extendTest, ite_eq_right hx,
    test_eq_integral (radius_pos _) ENNReal.toReal_nonneg]
  have hint := integrable_slope.1.mono_set (Ioi_subset_Ioi (ENNReal.toReal_nonneg (a := x)))
  apply tendsto_integral_of_dominated_convergence slope
  · intro n
    exact (((bump (radius n) (radius_pos n)).contDiff.continuous (n := 1)).mul
      contDiff_slope.continuous).aestronglyMeasurable
  · exact hint
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 := ENNReal.toReal_nonneg.trans (mem_Ioi.1 hs).le
    rw [Real.norm_of_nonneg (mul_nonneg (bump _ _).nonneg (slope_bounds hs0).1)]
    exact mul_le_of_le_one_left (slope_bounds hs0).1 (bump _ _).le_one
  · apply ae_of_all
    intro s
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_radius |s|] with n hs
    have he := (bump_one (radius_pos n) hs).eq_of_nhds
    change bump (radius n) (radius_pos n) s = 1 at he
    simp [he]

private noncomputable def alive (x : ℝ≥0∞) : ℝ := if x = ⊤ then 0 else 1

private theorem tendsto_generator (x : ℝ≥0∞) :
    Tendsto (fun n => extendTest
      (diffusionGenerator explosionDrift (fun y => y) (test (radius_pos n))) x)
      atTop (𝓝 (-alive x)) := by
  by_cases hx : x = ⊤
  · simp [hx, alive, extendTest]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_lt_radius |x.toReal|] with n hn
  have he := bump_one (radius_pos n) hn
  have he' := he.eq_of_nhds
  change bump (radius n) (radius_pos n) x.toReal = 1 at he'
  simp [extendTest, hx, alive, generator_test (radius_pos n) ENNReal.toReal_nonneg,
    he', he.deriv_eq]

private theorem measurable_extendTest {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (extendTest f) :=
  measurable_const.ite (measurableSet_singleton _) (hf.comp ENNReal.measurable_toReal)

private theorem measurable_generator {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Measurable (diffusionGenerator explosionDrift (fun y => y) f) := by
  have h₁ := (contDiff_succ_iff_deriv (n := 1)).1 hf |>.2.2
  have h₂ := h₁.continuous_deriv (n := 1) le_rfl
  have hb : Measurable explosionDrift := by
    unfold explosionDrift
    apply measurable_const.ite (measurableSet_singleton _)
    have hS : Continuous explosionScale :=
      continuous_iff_continuousAt.2 fun x => (hasDerivAt_scale x).continuousAt
    fun_prop
  unfold diffusionGenerator
  exact ((measurable_id.div_const 2).mul h₂.measurable).add (hb.mul h₁.continuous.measurable)

private theorem norm_extendTest_le {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x, 0 ≤ x → ‖f x‖ ≤ C) (x : ℝ≥0∞) : ‖extendTest f x‖ ≤ C := by
  by_cases hx : x = ⊤
  · simpa [extendTest, hx] using hC
  · simpa [extendTest, hx] using hf x.toReal ENNReal.toReal_nonneg

private theorem potential_zero : potential 0 = meanExplosionTime := by
  simpa [potential, extendTest] using integrable_slope.2

private theorem norm_test_bound {r : ℝ} (hr : 0 < r) (x : ℝ≥0∞) :
    ‖extendTest (test hr) x‖ ≤ meanExplosionTime := by
  have hC := (test_bounds hr (x := 0) le_rfl).1.trans
    (test_bounds hr (x := 0) le_rfl).2
  apply norm_extendTest_le hC _ x
  intro y hy
  rw [Real.norm_of_nonneg (test_bounds hr hy).1]
  exact (test_bounds hr hy).2

private theorem potential_nonneg (x : ℝ≥0∞) : 0 ≤ potential x := by
  apply ge_of_tendsto' (tendsto_test x)
  intro n
  by_cases hx : x = ⊤
  · simp [extendTest, hx]
  · simpa [extendTest, hx] using (test_bounds (radius_pos n) ENNReal.toReal_nonneg).1

private theorem norm_potential_bound (x : ℝ≥0∞) : ‖potential x‖ ≤ meanExplosionTime :=
  le_of_tendsto' (tendsto_test x).norm fun n => norm_test_bound (radius_pos n) x

/-! ### Application of the martingale problem -/

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
  {μ : Measure Ω} {Y : ℝ≥0 → Ω → ℝ≥0∞}

private theorem measurable_process (hY : IsExplodingSolution ℱ μ Y)
    (t : ℝ≥0) : Measurable (Y t) :=
  ((hY.2.1 t).mono (ℱ.le t)).measurable

private noncomputable def elapsed (Y : ℝ≥0 → Ω → ℝ≥0∞) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in (0 : ℝ)..(t : ℝ), alive (Y (Real.toNNReal s) ω)

private theorem measurable_alive : Measurable alive :=
  measurable_const.ite (measurableSet_singleton _) measurable_const

private theorem alive_nonneg (x : ℝ≥0∞) : 0 ≤ alive x := by
  unfold alive
  split <;> norm_num

omit mΩ in
private theorem elapsed_nonneg (t : ℝ≥0) (ω : Ω) : 0 ≤ elapsed Y t ω :=
  intervalIntegral.integral_nonneg (NNReal.coe_nonneg t) fun _ _ => alive_nonneg _

private theorem elapsed_mono (hY : IsExplodingSolution ℱ μ Y) (ω : Ω) :
    Monotone fun t => elapsed Y t ω := by
  intro t u htu
  have ha : Measurable (fun s : ℝ => alive (Y (Real.toNNReal s) ω)) :=
    measurable_alive.comp ((hY.1 ω).comp continuous_real_toNNReal).measurable
  simp only [elapsed, intervalIntegral.integral_of_le (NNReal.coe_nonneg _)]
  apply setIntegral_mono_set _ (ae_of_all _ fun s => alive_nonneg _)
    (ae_of_all _ fun _ hs => Ioc_subset_Ioc_right (NNReal.coe_le_coe.2 htu) hs)
  exact Integrable.of_bound ha.aestronglyMeasurable 1 (ae_of_all _ fun s => by
    unfold alive
    split <;> norm_num)

private theorem integral_test_generator [IsProbabilityMeasure μ]
    (hY : IsExplodingSolution ℱ μ Y) {r : ℝ} (hr : 0 < r) (t : ℝ≥0) :
    let F := fun v ω => extendTest (test hr) (Y v ω)
    let I := fun ω => ∫ s in (0 : ℝ)..(t : ℝ),
      extendTest (diffusionGenerator explosionDrift (fun y => y) (test hr))
        (Y (Real.toNNReal s) ω)
    Integrable I μ ∧ ∫ ω, I ω ∂μ = (∫ ω, F t ω ∂μ) - ∫ ω, F 0 ω ∂μ := by
  intro F I
  have hMstruct := hY.2.2.2 (test hr) (contDiff_test hr) (compactSupport_test hr)
  have hM : Integrable (fun ω => F t ω - F 0 ω - I ω) μ := hMstruct.integrable t
  have hM0 : ∫ ω, F t ω - F 0 ω - I ω ∂μ = 0 := by
    have h := hMstruct.setIntegral_eq (zero_le (a := t)) MeasurableSet.univ
    simpa only [setIntegral_univ, NNReal.coe_zero, intervalIntegral.integral_same,
      sub_self, integral_zero] using h.symm
  have hF (v : ℝ≥0) : Integrable (F v) μ :=
    Integrable.of_bound
      (((measurable_extendTest (contDiff_test hr).continuous.measurable).comp
        (measurable_process hY v)).aestronglyMeasurable)
      meanExplosionTime (ae_of_all _ fun ω => norm_test_bound hr (Y v ω))
  have hd : (fun ω => F t ω - F 0 ω - (F t ω - F 0 ω - I ω)) = I := by
    ext ω
    ring
  rw [← hd]
  refine ⟨((hF t).sub (hF 0)).sub hM, ?_⟩
  change (∫ ω, (F t - F 0) ω - (F t ω - F 0 ω - I ω) ∂μ) = _
  rw [integral_sub ((hF t).sub (hF 0)) hM, integral_sub' (hF t) (hF 0), hM0, sub_zero]

private theorem integral_elapsed [IsProbabilityMeasure μ] (hY : IsExplodingSolution ℱ μ Y)
    (h0 : ∀ᵐ ω ∂μ, Y 0 ω = 0) (t : ℝ≥0) :
    Integrable (elapsed Y t) μ ∧
      (∫ ω, elapsed Y t ω ∂μ) = meanExplosionTime - ∫ ω, potential (Y t ω) ∂μ := by
  let F := fun n v ω => extendTest (test (radius_pos n)) (Y v ω)
  let L := fun n : ℕ => extendTest
    (diffusionGenerator explosionDrift (fun y => y) (test (radius_pos n)))
  let I := fun n ω => ∫ s in (0 : ℝ)..(t : ℝ), L n (Y (Real.toNNReal s) ω)
  obtain ⟨B, hB, hB'⟩ := exists_bump_deriv_bound
  have hC : 0 ≤ 1 + B := add_nonneg zero_le_one hB
  have hL (n : ℕ) (x : ℝ≥0∞) : ‖L n x‖ ≤ 1 + B :=
    norm_extendTest_le hC (fun _ hx => generator_test_bound (radius_pos n) hB hB' hx) x
  have hIp (ω : Ω) : Tendsto (fun n => I n ω) atTop (𝓝 (-elapsed Y t ω)) := by
    simp only [I, elapsed, intervalIntegral.integral_of_le (NNReal.coe_nonneg t), ← integral_neg]
    apply tendsto_integral_of_dominated_convergence (fun _ => 1 + B)
    · intro n
      exact ((measurable_extendTest (measurable_generator (contDiff_test (radius_pos n)))).comp
        ((hY.1 ω).comp continuous_real_toNNReal).measurable).aestronglyMeasurable
    · exact integrableOn_const (by simp)
    · exact fun n => ae_of_all _ fun s => hL n (Y (Real.toNNReal s) ω)
    · exact ae_of_all _ fun s => tendsto_generator (Y (Real.toNNReal s) ω)
  have hI (n : ℕ) : Integrable (I n) μ := (integral_test_generator hY (radius_pos n) t).1
  have hIb (n : ℕ) (ω : Ω) : ‖I n ω‖ ≤ (1 + B) * (t : ℝ) := by
    simpa [I, abs_of_nonneg (NNReal.coe_nonneg t)] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun s => L n (Y (Real.toNNReal s) ω)) (a := 0) (b := (t : ℝ))
        (fun s _ => hL n (Y (Real.toNNReal s) ω)))
  have hEmeas : AEStronglyMeasurable (elapsed Y t) μ := by
    have h := aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hI n).aestronglyMeasurable) (ae_of_all _ hIp)
    have he : (-(fun ω => -elapsed Y t ω) : Ω → ℝ) = elapsed Y t := by
      ext ω
      exact neg_neg _
    rw [← he]
    exact h.neg
  have hEint : Integrable (elapsed Y t) μ :=
    Integrable.of_bound hEmeas ((1 + B) * (t : ℝ)) (ae_of_all _ fun ω => by
      simpa using le_of_tendsto' (hIp ω).norm (fun n => hIb n ω))
  have hlimI : Tendsto (fun n => ∫ ω, I n ω ∂μ) atTop
      (𝓝 (-(∫ ω, elapsed Y t ω ∂μ))) := by
    rw [← integral_neg]
    exact tendsto_integral_of_dominated_convergence (fun _ => (1 + B) * (t : ℝ))
      (fun n => (hI n).aestronglyMeasurable) (integrable_const _) (fun n => ae_of_all _ (hIb n))
      (ae_of_all _ hIp)
  have hlimF (v : ℝ≥0) : Tendsto (fun n => ∫ ω, F n v ω ∂μ) atTop
      (𝓝 (∫ ω, potential (Y v ω) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => meanExplosionTime)
      (fun n => ((measurable_extendTest (contDiff_test (radius_pos n)).continuous.measurable).comp
        (measurable_process hY v)).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun ω => norm_test_bound (radius_pos n) (Y v ω))
      (ae_of_all _ fun ω => tendsto_test (Y v ω))
  have hid := ((hlimF t).sub (hlimF 0)).congr fun n =>
    (integral_test_generator hY (radius_pos n) t).2.symm
  have hinit : ∫ ω, potential (Y 0 ω) ∂μ = meanExplosionTime := by
    calc
      _ = ∫ _ω, meanExplosionTime ∂μ := by
        apply integral_congr_ae
        filter_upwards [h0] with ω hω
        rw [hω, potential_zero]
      _ = _ := by simp
  refine ⟨hEint, ?_⟩
  have hh := tendsto_nhds_unique hlimI hid
  rw [hinit] at hh
  linarith

private theorem elapsed_eq_of_hits (hY : IsExplodingSolution ℱ μ Y) {ω : Ω}
    (h : ∃ t, Y t ω = ⊤) (t : ℝ≥0) :
    elapsed Y t ω = min (t : ℝ) (explosionTime Y ω : ℝ) := by
  let T := explosionTime Y ω
  have hclosed : IsClosed {s | Y s ω = ⊤} := isClosed_singleton.preimage (hY.1 ω)
  have htop : Y T ω = ⊤ := hclosed.csInf_mem h (OrderBot.bddBelow _)
  have hle (s : ℝ≥0) : Y s ω = ⊤ ↔ T ≤ s :=
    ⟨fun hs => csInf_le (OrderBot.bddBelow _) hs, fun hs => hY.2.2.1 ω T s hs htop⟩
  let τ : ℝ := T
  have he : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) (t : ℝ)),
      alive (Y (Real.toNNReal s) ω) = (Iic τ).indicator (fun _ => (1 : ℝ)) s := by
    have hn : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ τ := by simp [ae_iff, measure_singleton]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_mono Measure.restrict_le_self hn] with s hs hne
    have hs' : Y (Real.toNNReal s) ω = ⊤ ↔ τ ≤ s := by
      rw [hle, ← NNReal.coe_le_coe, Real.coe_toNNReal _ (mem_Ioc.1 hs).1.le]
    by_cases hss : τ ≤ s
    · simp [alive, hs'.2 hss, not_le.2 (hss.lt_of_ne (Ne.symm hne))]
    · simp [alive, mt hs'.1 hss, (le_of_not_ge hss)]
  rw [elapsed, intervalIntegral.integral_of_le (NNReal.coe_nonneg t), integral_congr_ae he,
    integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have hset : Iic τ ∩ Ioc (0 : ℝ) (t : ℝ) = Ioc 0 (min (t : ℝ) τ) := by
    ext s
    simp [le_min_iff, and_assoc, and_left_comm, and_comm]
  rw [hset]
  simp [Real.volume_real_Ioc_of_le (le_min (NNReal.coe_nonneg t) (NNReal.coe_nonneg T)), τ, T]

private theorem explosionTime_eq_mean [IsProbabilityMeasure μ]
    (hY : IsExplodingSolution ℱ μ Y) (h0 : ∀ᵐ ω ∂μ, Y 0 ω = 0) :
    Integrable (fun ω => (explosionTime Y ω : ℝ)) μ ∧
      ∫ ω, (explosionTime Y ω : ℝ) ∂μ = meanExplosionTime := by
  let A := fun (n : ℕ) => elapsed Y (n : ℝ≥0)
  let V := fun ω => ⨆ n, ENNReal.ofReal (A n ω)
  have hAi (n : ℕ) : Integrable (A n) μ := (integral_elapsed hY h0 _).1
  have hA₀ (n : ℕ) (ω : Ω) : 0 ≤ A n ω := elapsed_nonneg _ _
  have hAm (ω : Ω) : Monotone fun n => ENNReal.ofReal (A n ω) := fun _ _ hij =>
    ENNReal.ofReal_le_ofReal (elapsed_mono hY ω (by exact_mod_cast hij))
  have hVm : AEMeasurable V μ := AEMeasurable.iSup fun n => (hAi n).aemeasurable.ennreal_ofReal
  have hVint : ∫⁻ ω, V ω ∂μ = ⨆ n, ENNReal.ofReal (∫ ω, A n ω ∂μ) := by
    dsimp only [V]
    rw [lintegral_iSup' (fun n => (hAi n).aemeasurable.ennreal_ofReal) (ae_of_all _ hAm)]
    congr with n
    exact (ofReal_integral_eq_lintegral_ofReal (hAi n) (ae_of_all _ (hA₀ n))).symm
  have hVfin : ∫⁻ ω, V ω ∂μ ≠ ⊤ := by
    rw [hVint]
    apply ne_of_lt
    calc
      _ ≤ ENNReal.ofReal meanExplosionTime := by
        apply iSup_le
        intro n
        apply ENNReal.ofReal_le_ofReal
        change (∫ ω, elapsed Y (n : ℝ≥0) ω ∂μ) ≤ _
        rw [(integral_elapsed hY h0 _).2]
        exact sub_le_self _ (integral_nonneg fun ω => potential_nonneg (Y _ ω))
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hhits : ∀ᵐ ω ∂μ, ∃ t, Y t ω = ⊤ := by
    filter_upwards [ae_lt_top' hVm hVfin] with ω hω
    by_contra! hn
    have hc (n : ℕ) : A n ω = n := by
      simp [A, elapsed, alive, hn, intervalIntegral.integral_const]
    have hv : V ω = ⊤ := by simp [V, hc, ENNReal.iSup_natCast]
    exact hω.ne hv
  have hAeq : ∀ᵐ ω ∂μ, ∀ n, A n ω = min (n : ℝ) (explosionTime Y ω : ℝ) := by
    filter_upwards [hhits] with ω hω
    intro n
    simpa [A] using elapsed_eq_of_hits hY hω (n : ℝ≥0)
  have hAlim : ∀ᵐ ω ∂μ, Tendsto (fun n => A n ω) atTop
      (𝓝 (explosionTime Y ω : ℝ)) := by
    filter_upwards [hAeq] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈(explosionTime Y ω : ℝ)⌉₊] with n hn
    rw [hω, min_eq_right ((Nat.le_ceil _).trans (by exact_mod_cast hn))]
  have hVm' : V =ᵐ[μ] fun ω => ENNReal.ofReal (explosionTime Y ω : ℝ) := by
    filter_upwards [hAlim] with ω hω
    exact tendsto_nhds_unique (tendsto_atTop_iSup (hAm ω))
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hω)
  have hTint : Integrable (fun ω => (explosionTime Y ω : ℝ)) μ := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hAi n).aestronglyMeasurable)
      hAlim, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => NNReal.coe_nonneg _),
      ← lintegral_congr_ae hVm']
    exact lt_top_iff_ne_top.2 hVfin
  have hlimP : Tendsto (fun n : ℕ => ∫ ω, potential (Y (n : ℝ≥0) ω) ∂μ) atTop (𝓝 0) := by
    have hmeas (n : ℕ) : AEStronglyMeasurable (fun ω => potential (Y (n : ℝ≥0) ω)) μ :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun k => ((measurable_extendTest (contDiff_test (radius_pos k)).continuous.measurable).comp
          (measurable_process hY (n : ℝ≥0))).aestronglyMeasurable)
        (ae_of_all _ fun ω => tendsto_test (Y (n : ℝ≥0) ω))
    simpa using tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
      (fun _ => meanExplosionTime) hmeas (integrable_const _)
      (fun n => ae_of_all _ fun ω => norm_potential_bound (Y (n : ℝ≥0) ω))
      (by
        filter_upwards [hhits] with ω hω
        obtain ⟨t, ht⟩ := hω
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈(t : ℝ)⌉₊] with n hn
        have htn : t ≤ (n : ℝ≥0) := by
          rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
          exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
        simp [potential, extendTest, hY.2.2.1 ω t _ htn ht])
  have hlimA : Tendsto (fun n => ∫ ω, A n ω ∂μ) atTop (𝓝 meanExplosionTime) := by
    have h := hlimP.const_sub meanExplosionTime
    rw [sub_zero] at h
    exact h.congr fun (n : ℕ) => (integral_elapsed hY h0 (n : ℝ≥0)).2.symm
  refine ⟨hTint, tendsto_nhds_unique ?_ hlimA⟩
  exact integral_tendsto_of_tendsto_of_monotone hAi hTint
    (ae_of_all _ fun ω _ _ hnm => elapsed_mono hY ω (by exact_mod_cast hnm)) hAlim

end Helpers

/-- **Mean explosion time of the diffusion conditioned to explode.** For every sample space
`Ω`, filtration `ℱ`, probability measure `μ` and process `Y` solving the martingale problem
`IsExplodingSolution ℱ μ Y` with `Y 0 = 0` almost surely, the explosion time
`T_Y* = explosionTime Y` is integrable and `E[T_Y*] = 4 c_cat / √π`, with
`c_cat = Real.catalanConstant`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431,
arXiv:1005.5536 (not read; unverified), Lemma 6.3, equation (6.8). -/
public theorem explosionTime_mean (Ω : Type) [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 mΩ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ℝ≥0 → Ω → ℝ≥0∞)
    (hY : IsExplodingSolution ℱ μ Y) (hY0 : ∀ᵐ ω ∂μ, Y 0 ω = 0) :
    Integrable (fun ω => (explosionTime Y ω : ℝ)) μ ∧
      ∫ ω, (explosionTime Y ω : ℝ) ∂μ = 4 * Real.catalanConstant / √π
    := by
  rw [← meanExplosionTime_eq]
  exact explosionTime_eq_mean hY hY0

end WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted
