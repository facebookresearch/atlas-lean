/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Green integral and Catalan's constant

An arctangent integral representation of Catalan's constant, integrability of the
explosion-time Green function, and evaluation of its integral by Gaussian rescaling,
Fubini's theorem, and a rational substitution.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431,
doi:10.1007/s00285-010-0382-4; arXiv:1005.5536v2 (numbering of the arXiv version), Sections 2,
3, 4 and 6.
-/

@[expose] public section

open MeasureTheory Set Real Filter
open scoped Topology

namespace Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepMeanExplosionTimeEq

open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep

private theorem gaussian_moment (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun x : ℝ => x * exp (-x ^ 2)) (Ioi a) ∧
      (∫ x in Ioi a, x * exp (-x ^ 2)) = exp (-a ^ 2) / 2 := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => -exp (-y ^ 2) / 2)
      (x * exp (-x ^ 2)) x := by
    convert (((((hasDerivAt_id x).pow 2).neg).exp).neg.div_const 2) using 1
    · ext y
      dsimp
    · dsimp
      ring
  have ht : Tendsto (fun x : ℝ => -exp (-x ^ 2) / 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
    have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)
    simpa using he.neg.div_const 2
  have hp (x : ℝ) (hx : x ∈ Ioi a) : 0 ≤ x * exp (-x ^ 2) :=
    mul_nonneg (ha.trans hx.le) (exp_pos _).le
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hd x) hp ht, ?_⟩
  simpa only [zero_sub, neg_div, neg_neg] using
    integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => hd x) hp ht
private theorem gaussian_tail_le (x : ℝ) (hx : 0 < x) :
    (∫ y in Ioi x, exp (-y ^ 2)) ≤ exp (-x ^ 2) / (2 * x) := by
  have hg : IntegrableOn (fun y : ℝ => exp (-y ^ 2)) (Ioi x) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Ioi x)
  have hm := gaussian_moment x hx.le
  have hle : (∫ y in Ioi x, exp (-y ^ 2)) ≤
      ∫ y in Ioi x, (y * exp (-y ^ 2)) / x := by
    apply setIntegral_mono_on hg (hm.1.div_const x) measurableSet_Ioi
    intro y hy
    apply (le_div_iff₀ hx).2
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hy.le (exp_pos (-y ^ 2)).le
  rw [integral_div, hm.2] at hle
  simpa [div_div, mul_comm] using hle
private theorem explosionScale_bounds (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ explosionScale x ∧ explosionScale x ≤ x ∧ explosionScale x ≤ √π / 2 := by
  have hg : Integrable (fun y : ℝ => exp (-y ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hi : IntervalIntegrable (fun y : ℝ => exp (-y ^ 2)) volume 0 x :=
    hg.intervalIntegrable
  have he : explosionScale x = ∫ y in Ioc 0 x, exp (-y ^ 2) :=
    intervalIntegral.integral_of_le hx
  refine ⟨?_, ?_, ?_⟩
  · rw [he]
    exact integral_nonneg fun _ => (exp_pos _).le
  · unfold explosionScale
    calc
      _ ≤ ∫ y in (0 : ℝ)..x, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hx hi intervalIntegrable_const
          (fun y _ => exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg y)))
      _ = x := by simp
  · rw [he]
    calc
      _ ≤ ∫ y in Ioi (0 : ℝ), exp (-y ^ 2) :=
        setIntegral_mono_set (s := Ioc 0 x) (t := Ioi 0) hg.integrableOn
          (ae_of_all _ fun y => (exp_pos (-y ^ 2)).le) (ae_of_all _ fun _ hy => hy.1)
      _ = √π / 2 := by simpa using integral_gaussian_Ioi (1 : ℝ)
private theorem gaussian_tail_eq (x : ℝ) (hx : 0 ≤ x) :
    (∫ y in Ioi x, exp (-y ^ 2)) = √π / 2 - explosionScale x := by
  have hg : IntegrableOn (fun y : ℝ => exp (-y ^ 2)) (Ioi 0) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Ioi 0)
  have h := intervalIntegral.integral_Ioi_sub_Ioi hg hx
  have hv : (∫ y in Ioi (0 : ℝ), exp (-y ^ 2)) = √π / 2 := by
    simpa using integral_gaussian_Ioi (1 : ℝ)
  rw [hv] at h
  change √π / 2 - _ = explosionScale x at h
  linarith
private theorem explosionGreen_nonneg (x : ℝ) (hx : 0 < x) :
    0 ≤ explosionGreen 0 x := by
  rw [explosionGreen, ite_eq_left hx.le]
  exact div_nonneg (mul_nonneg (by positivity)
    (mul_nonneg (integral_nonneg fun _ => (exp_pos _).le)
      (explosionScale_bounds x hx.le).1)) (by positivity)
/-- For `0 < x`, upper bounds `T` on the Gaussian tail `∫_x^∞ exp (-y ^ 2) dy` and `S` on
`explosionScale x` give `explosionGreen 0 x ≤ 4 / √π * (T * S) / (x * exp (-x ^ 2))`. -/
private theorem explosionGreen_le_of_bounds (x T S : ℝ) (hx : 0 < x)
    (hT : (∫ y in Ioi x, exp (-y ^ 2)) ≤ T) (hS : explosionScale x ≤ S) :
    explosionGreen 0 x ≤ 4 / √π * (T * S) / (x * exp (-x ^ 2)) := by
  rw [explosionGreen, ite_eq_left hx.le]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul hT hS (explosionScale_bounds x hx.le).1
    ((integral_nonneg fun _ => (exp_pos _).le).trans hT)
private theorem explosionGreen_le_near (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) :
    explosionGreen 0 x ≤ 2 * exp 1 := by
  have hs := explosionScale_bounds x hx.le
  have ht : (∫ y in Ioi x, exp (-y ^ 2)) ≤ √π / 2 := by
    rw [gaussian_tail_eq x hx.le]
    linarith
  have hp : 0 < √π := sqrt_pos.2 pi_pos
  calc
    _ ≤ 4 / √π * ((√π / 2) * x) / (x * exp (-x ^ 2)) :=
      explosionGreen_le_of_bounds x (√π / 2) x hx ht hs.2.1
    _ = 2 * exp (x ^ 2) := by
      rw [exp_neg, ← one_div]
      field_simp
      norm_num
    _ ≤ 2 * exp 1 := by
      apply mul_le_mul_of_nonneg_left (exp_le_exp.2 _) (by norm_num)
      nlinarith
private theorem explosionGreen_le_far (x : ℝ) (hx : 0 < x) :
    explosionGreen 0 x ≤ 1 / x ^ 2 := by
  have hp : 0 < √π := sqrt_pos.2 pi_pos
  calc
    _ ≤ 4 / √π * ((exp (-x ^ 2) / (2 * x)) * (√π / 2)) /
        (x * exp (-x ^ 2)) :=
      explosionGreen_le_of_bounds x (exp (-x ^ 2) / (2 * x)) (√π / 2) hx
        (gaussian_tail_le x hx) (explosionScale_bounds x hx.le).2.2
    _ = 1 / x ^ 2 := by field_simp; norm_num
/-- If `explosionGreen 0` is continuous on `Ioi 0`, then on a measurable subset `s` of `Ioi 0`
it is integrable whenever it is bounded pointwise on `s` by a function `g` integrable on `s`. -/
private theorem integrableOn_explosionGreen_of_le (hc : ContinuousOn (explosionGreen 0) (Ioi 0))
    {s : Set ℝ} (hms : MeasurableSet s) (hs : s ⊆ Ioi 0) {g : ℝ → ℝ}
    (hg : IntegrableOn g s) (hle : ∀ x ∈ s, explosionGreen 0 x ≤ g x) :
    IntegrableOn (explosionGreen 0) s :=
  hg.mono_nonneg ((hc.mono hs).aestronglyMeasurable hms)
    (ae_restrict_of_forall_mem hms fun x hx => explosionGreen_nonneg x (hs hx))
    (ae_restrict_of_forall_mem hms hle)
private theorem integrable_explosionGreen : IntegrableOn (explosionGreen 0) (Ioi 0) := by
  have hcS : Continuous explosionScale := by
    exact intervalIntegral.continuous_primitive
      (fun a b => (by fun_prop : Continuous (fun y : ℝ => exp (-y ^ 2))).intervalIntegrable a b) 0
  have hc : ContinuousOn (explosionGreen 0) (Ioi 0) := by
    have h : ContinuousOn
        (fun x : ℝ => 4 / √π * ((√π / 2 - explosionScale x) * explosionScale x) /
          (x * exp (-x ^ 2))) (Ioi 0) := by
      have hn : Continuous (fun x : ℝ =>
          4 / √π * ((√π / 2 - explosionScale x) * explosionScale x)) :=
        continuous_const.mul ((continuous_const.sub hcS).mul hcS)
      have hd : Continuous (fun x : ℝ => x * exp (-x ^ 2)) :=
        continuous_id.mul (Real.continuous_exp.comp (continuous_id.pow 2).neg)
      exact hn.continuousOn.div hd.continuousOn
        (fun x hx => mul_ne_zero hx.ne' (exp_ne_zero _))
    apply h.congr
    intro x hx
    change 0 < x at hx
    simp only [explosionGreen, ite_eq_left hx.le, gaussian_tail_eq x hx.le]
  have hnear : IntegrableOn (explosionGreen 0) (Ioc 0 1) :=
    integrableOn_explosionGreen_of_le hc measurableSet_Ioc Ioc_subset_Ioi_self
      (integrable_const (2 * exp (1 : ℝ))) fun x hx => explosionGreen_le_near x hx.1 hx.2
  have hpow : IntegrableOn (fun x : ℝ => 1 / x ^ 2) (Ioi 1) := by
    have hi := (integrableOn_Ioi_rpow_iff (s := -2) (t := 1) one_pos).2 (by norm_num)
    refine hi.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := (zero_lt_one.trans hx).le
    norm_num [Real.rpow_neg hx0, one_div]
  have hfar : IntegrableOn (explosionGreen 0) (Ioi 1) :=
    integrableOn_explosionGreen_of_le hc measurableSet_Ioi (Ioi_subset_Ioi zero_le_one) hpow
      fun x hx => explosionGreen_le_far x (zero_lt_one.trans hx)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hnear.union hfar
private theorem gaussian_scaled_moment (c : ℝ) (hc : 0 < c) :
    (∫ x in Ioi (0 : ℝ), x * exp (-c * x ^ 2)) = 1 / (2 * c) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := c)
    (by norm_num) (by norm_num) hc
  simpa [Real.rpow_one, Real.rpow_two, Real.rpow_neg_one, Real.Gamma_one,
    mul_comm, mul_assoc] using h
private theorem gaussian_unit_integrals (x : ℝ) (hx : 0 < x) :
    (∫ a in Ioo (0 : ℝ) 1, exp (-(x * a) ^ 2)) = explosionScale x / x ∧
    (∫ b in Ioi (1 : ℝ), exp (-(x * b) ^ 2)) =
      (∫ y in Ioi x, exp (-y ^ 2)) / x := by
  constructor
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    simpa [mul_zero, mul_one, smul_eq_mul, div_eq_mul_inv, mul_comm, explosionScale] using
      intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
        (fun y : ℝ => exp (-y ^ 2)) hx.ne'
  · simpa [mul_one, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      integral_comp_mul_left_Ioi (fun y : ℝ => exp (-y ^ 2)) 1 hx
private theorem gaussian_double_integral :
    (√π / 4) * meanExplosionTime =
      ∫ b in Ioi (1 : ℝ), ∫ a in Ioo (0 : ℝ) 1,
        1 / (2 * (a ^ 2 + b ^ 2 - 1)) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let ν : Measure (ℝ × ℝ) :=
    (volume.restrict (Ioi 1)).prod (volume.restrict (Ioo 0 1))
  let f : ℝ → ℝ × ℝ → ℝ := fun x p => x * exp (x ^ 2) *
    (exp (-(x * p.1) ^ 2) * exp (-(x * p.2) ^ 2))
  have hslice (x : ℝ) (hx : 0 < x) : Integrable (f x) ν := by
    have hg : Integrable (fun y : ℝ => exp (-(x * y) ^ 2)) := by
      have h := integrable_exp_neg_mul_sq (b := x ^ 2) (sq_pos_of_pos hx)
      simpa [mul_pow] using h
    exact ((hg.integrableOn (s := Ioi 1)).mul_prod
      (hg.integrableOn (s := Ioo 0 1))).const_mul (x * exp (x ^ 2))
  have hval (x : ℝ) (hx : 0 < x) : ∫ p, f x p ∂ν = √π / 4 * explosionGreen 0 x := by
    have hu := gaussian_unit_integrals x hx
    rw [show (fun p => f x p) = fun p : ℝ × ℝ => (x * exp (x ^ 2)) *
        (exp (-(x * p.1) ^ 2) * exp (-(x * p.2) ^ 2)) from rfl,
      integral_const_mul]
    rw [show ν = (volume.restrict (Ioi 1)).prod (volume.restrict (Ioo 0 1)) from rfl,
      integral_prod_mul (fun b : ℝ => exp (-(x * b) ^ 2)) (fun a : ℝ => exp (-(x * a) ^ 2)),
      hu.1, hu.2, explosionGreen, ite_eq_left hx.le, exp_neg]
    have hp : 0 < √π := sqrt_pos.2 pi_pos
    field_simp
  have hnorm (x : ℝ) (hx : 0 < x) :
      (∫ p, ‖f x p‖ ∂ν) = √π / 4 * explosionGreen 0 x := by
    rw [← hval x hx]
    apply integral_congr_ae
    apply ae_of_all
    intro p
    dsimp [f]
    rw [abs_of_nonneg (by positivity)]
  have hf : Integrable (Function.uncurry f) (μ.prod ν) := by
    apply (integrable_prod_iff (by
      exact (by fun_prop : Continuous (Function.uncurry f)).aestronglyMeasurable)).2
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact hslice x hx
    · apply (integrable_explosionGreen.const_mul (√π / 4)).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (hnorm x hx).symm
  have hp : ∀ᵐ p ∂ν, 1 < p.1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
    change ∀ᵐ p ∂(volume.restrict (Ioi (1 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1)),
      p ∈ (Ioi (1 : ℝ)) ×ˢ (Ioo (0 : ℝ) 1)
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.prod measurableSet_Ioo)).2
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
    exact ⟨hb, ha⟩
  have hv : (fun p => ∫ x, f x p ∂μ) =ᵐ[ν]
      fun p => 1 / (2 * (p.2 ^ 2 + p.1 ^ 2 - 1)) := by
    filter_upwards [hp] with p hp
    have hc : 0 < p.2 ^ 2 + p.1 ^ 2 - 1 := by nlinarith [hp.1, sq_nonneg p.2]
    have he (x : ℝ) : f x p = x * exp (-(p.2 ^ 2 + p.1 ^ 2 - 1) * x ^ 2) := by
      dsimp [f]
      rw [mul_assoc, ← exp_add, ← exp_add]
      congr 2
      ring
    simp_rw [he]
    exact gaussian_scaled_moment _ hc
  calc
    _ = ∫ x, ∫ p, f x p ∂ν ∂μ := by
      rw [meanExplosionTime, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (hval x hx).symm
    _ = ∫ p, ∫ x, f x p ∂μ ∂ν := integral_integral_swap hf
    _ = ∫ p, 1 / (2 * (p.2 ^ 2 + p.1 ^ 2 - 1)) ∂ν := integral_congr_ae hv
    _ = _ := by
      have hr : Integrable (fun p : ℝ × ℝ => 1 / (2 * (p.2 ^ 2 + p.1 ^ 2 - 1))) ν :=
        hf.integral_prod_right.congr hv
      exact (integral_integral (f := fun b a : ℝ => 1 / (2 * (a ^ 2 + b ^ 2 - 1))) hr).symm
private theorem rational_inner (b : ℝ) (hb : 1 < b) :
    (∫ a in Ioo (0 : ℝ) 1, 1 / (2 * (a ^ 2 + b ^ 2 - 1))) =
      arctan (1 / √(b ^ 2 - 1)) / (2 * √(b ^ 2 - 1)) := by
  have hp : 0 < b ^ 2 - 1 := by nlinarith
  have hc : 0 < √(b ^ 2 - 1) := sqrt_pos.2 hp
  calc
    _ = (∫ a in Ioo (0 : ℝ) 1, ((√(b ^ 2 - 1)) ^ 2 + a ^ 2)⁻¹) / 2 := by
      rw [← integral_div]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro a ha
      dsimp only
      rw [sq_sqrt hp.le]
      rw [show b ^ 2 - 1 + a ^ 2 = a ^ 2 + b ^ 2 - 1 by ring]
      simp [mul_inv_rev, div_eq_mul_inv]
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        integral_inv_sq_add_sq hc.ne']
      simp [div_eq_mul_inv, mul_comm, mul_assoc]
private theorem joukowski_deriv (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (fun x : ℝ => (x + x⁻¹) / 2) ((1 - x⁻¹ ^ 2) / 2)
      (Ioo 0 1) x := by
  convert (((hasDerivAt_id x).add ((hasDerivAt_id x).inv hx.1.ne')).div_const 2).hasDerivWithinAt
    using 1
  · ext y
    rfl
  · simp [div_eq_mul_inv, sub_eq_add_neg]
private theorem joukowski_inj : InjOn (fun x : ℝ => (x + x⁻¹) / 2) (Ioo 0 1) := by
  intro x hx y hy hxy
  have hprod : x * y < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
  have h : (x - y) * (x * y - 1) = 0 := by
    dsimp at hxy
    field_simp [hx.1.ne', hy.1.ne'] at hxy
    nlinarith
  rcases mul_eq_zero.1 h with h | h
  · linarith
  · linarith
private theorem joukowski_image : (fun x : ℝ => (x + x⁻¹) / 2) '' Ioo 0 1 = Ioi 1 := by
  ext b
  constructor
  · rintro ⟨x, hx, rfl⟩
    change 1 < (x + x⁻¹) / 2
    apply (lt_div_iff₀ (by norm_num)).2
    have he : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.1.ne'
    have hsq : 0 < (x - 1) ^ 2 := sq_pos_of_ne_zero (by linarith [hx.2])
    nlinarith [hx.1]
  · intro hb
    have hp : 0 < b ^ 2 - 1 := by nlinarith [show 1 < b from hb]
    have hs := sq_sqrt hp.le
    have hs0 := sqrt_nonneg (b ^ 2 - 1)
    have hb1 : 1 < b := hb
    have hx0 : 0 < b - √(b ^ 2 - 1) := by nlinarith
    have hx1 : b - √(b ^ 2 - 1) < 1 := by nlinarith
    refine ⟨b - √(b ^ 2 - 1), ⟨hx0, hx1⟩, ?_⟩
    field_simp [hx0.ne']
    nlinarith
private theorem joukowski_sqrt (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    √(((x + x⁻¹) / 2) ^ 2 - 1) = (1 - x ^ 2) / (2 * x) := by
  have hn : 0 < (1 - x ^ 2) / (2 * x) := by
    apply div_pos _ (mul_pos (by norm_num) hx.1)
    nlinarith [hx.1, hx.2]
  have he : ((x + x⁻¹) / 2) ^ 2 - 1 = ((1 - x ^ 2) / (2 * x)) ^ 2 := by
    field_simp [hx.1.ne']
    ring
  rw [he, sqrt_sq_eq_abs, abs_of_pos hn]
private theorem rational_integral :
    (∫ b in Ioi (1 : ℝ), ∫ a in Ioo (0 : ℝ) 1,
      1 / (2 * (a ^ 2 + b ^ 2 - 1))) = ∫ x in Ioo (0 : ℝ) 1, arctan x / x := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo joukowski_deriv
    joukowski_inj (fun b : ℝ => arctan (1 / √(b ^ 2 - 1)) / (2 * √(b ^ 2 - 1)))
  rw [joukowski_image] at h
  calc
    _ = ∫ b in Ioi (1 : ℝ), arctan (1 / √(b ^ 2 - 1)) / (2 * √(b ^ 2 - 1)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro b hb
      exact rational_inner b hb
    _ = _ := by
      rw [h]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      dsimp only
      rw [smul_eq_mul, joukowski_sqrt x hx]
      have ha : arctan (1 / ((1 - x ^ 2) / (2 * x))) = 2 * arctan x := by
        have hadd := arctan_add (x := x) (y := x) (by nlinarith [hx.1, hx.2])
        have he : 1 / ((1 - x ^ 2) / (2 * x)) = (x + x) / (1 - x * x) := by
          field_simp
          ring
        rw [he, ← hadd]
        ring
      rw [ha]
      have hd : (1 - x⁻¹ ^ 2) / 2 < 0 := by
        apply div_neg_of_neg_of_pos _ (by norm_num)
        have hi : 1 < x⁻¹ := (one_lt_inv₀ hx.1).2 hx.2
        nlinarith
      rw [abs_of_neg hd]
      field_simp [hx.1.ne', show 1 - x ^ 2 ≠ 0 by nlinarith [hx.1, hx.2]]
      ring

private theorem integral_arctan_div :
    (∫ x in Ioo (0 : ℝ) 1, arctan x / x) = Real.catalanConstant := by
  let f : ℕ → ℝ → ℝ := fun n x => (-1 : ℝ) ^ n * x ^ (2 * n) / (2 * (n : ℝ) + 1)
  have hpow (n : ℕ) : ∫ x in Ioo (0 : ℝ) 1, x ^ (2 * n) = 1 / (2 * (n : ℝ) + 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    simp
  have hint (n : ℕ) : IntegrableOn (f n) (Ioo 0 1) := by
    exact ((continuous_const.mul (continuous_id.pow (2 * n))).div_const _).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hnorm (n : ℕ) :
      (∫ x in Ioo (0 : ℝ) 1, ‖f n x‖) = 1 / (2 * (n : ℝ) + 1) ^ 2 := by
    calc
      _ = ∫ x in Ioo (0 : ℝ) 1, x ^ (2 * n) / (2 * (n : ℝ) + 1) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro x hx
        simp [f, Real.norm_eq_abs, abs_of_nonneg hx.1.le,
          abs_of_nonneg (by positivity : 0 ≤ 2 * (n : ℝ) + 1)]
      _ = _ := by rw [integral_div, hpow, div_div, pow_two]
  have hsum : Summable fun n => ∫ x in Ioo (0 : ℝ) 1, ‖f n x‖ := by
    refine Real.summable_catalanConstant_terms.norm.congr fun n => ?_
    rw [hnorm]
    simp [Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 2 * (n : ℝ) + 1)]
  have hpoint : (fun x => ∑' n, f n x) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x => arctan x / x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    apply HasSum.tsum_eq
    have h := (Real.hasSum_arctan (x := x)
      (by simpa [Real.norm_eq_abs, abs_of_pos hx.1] using hx.2)).div_const x
    convert h using 1
    ext n
    dsimp [f]
    push_cast
    rw [pow_succ]
    field_simp [hx.1.ne']
  rw [← integral_congr_ae hpoint, ← integral_tsum_of_summable_integral_norm hint hsum,
    Real.catalanConstant_eq_tsum]
  apply tsum_congr
  intro n
  dsimp [f]
  rw [integral_div, integral_const_mul, hpow]
  simp only [mul_div_assoc, div_div, pow_two]
  ring

/-- **Green integral of the diffusion conditioned to explode.** The integral
`∫₀^∞ G^{Y,*}(0, ξ) dξ` (`meanExplosionTime`) equals `4 c_cat / √π`, with
`c_cat = Real.catalanConstant`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
proof of Lemma 6.3, equation (6.10). -/
public theorem meanExplosionTime_eq : meanExplosionTime = 4 * Real.catalanConstant / √π
    := by
  have h := gaussian_double_integral
  rw [rational_integral, integral_arctan_div] at h
  have hp : 0 < √π := sqrt_pos.2 pi_pos
  apply (eq_div_iff hp.ne').2
  nlinarith

end Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepMeanExplosionTimeEq
