/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Centering the mean of a population characteristic

The correction uses all ages after the observation age. Integrating over a lifetime
cancels the part of the resulting double integral below that age. This calculation
requires no continuity of the mean at the observation age.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory

namespace Domains.Biology.CancerGenomics.PopulationSpectrumLimits

noncomputable section

variable {a r b : ℝ} {g : ℝ → ℝ}

/-- The coefficient from discounting the mean profile on the positive half-line. -/
@[expose] public def coefficient (a r : ℝ) (g : ℝ → ℝ) : ℝ :=
  (a + r) * ∫ x in Set.Ioi 0, exp (-r * x) * g x

/-- The mean profile minus its exponentially weighted future integral with factor `a + r`. -/
@[expose] public def residual (a r : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  g s - (a + r) * exp (r * s) * ∫ x in Set.Ioi s, exp (-r * x) * g x

/-- A measurable profile has a measurable residual at any pair of rates. -/
public theorem measurable_residual (hg : Measurable g) (a r : ℝ) :
    Measurable (residual a r g) := by
  have h : Measurable (fun s : ℝ ↦ ∫ x in Set.Ioi s, exp (-r * x) * g x) := by
    simp_rw [← integral_indicator measurableSet_Ioi]
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    exact (Measurable.indicator (f := fun p : ℝ × ℝ ↦ exp (-r * p.2) * g p.2)
      (by fun_prop) (measurableSet_lt measurable_fst measurable_snd)).stronglyMeasurable
  exact hg.sub ((measurable_const.mul (by fun_prop)).mul h)

/-- If the profile vanishes at negative ages, the residual there is exactly the
negative coefficient times the growth factor, for arbitrary rates. -/
public theorem residual_neg (hz : ∀ x < 0, g x = 0) (a r : ℝ) {s : ℝ} (hs : s < 0) :
    residual a r g s = -coefficient a r g * exp (r * s) := by
  have he : (∫ x in Set.Ioi s, exp (-r * x) * g x) =
      ∫ x in Set.Ioi 0, exp (-r * x) * g x := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · simp [Set.indicator, hz _ h]
    · simp [Set.indicator, h, hs.trans h]
  rw [residual, hz s hs, he, coefficient]
  ring

/-- For positive rates and a profile bounded in absolute value by `b`, the absolute
residual at any real age is at most `b + (a + r) * b / r`. -/
public theorem abs_residual_le (ha : 0 < a) (hr : 0 < r) (hb : ∀ x, |g x| ≤ b) (s : ℝ) :
    |residual a r g s| ≤ b + (a + r) * b / r := by
  have ht : |∫ x in Set.Ioi s, exp (-r * x) * g x| ≤
      (∫ x in Set.Ioi s, exp (-r * x) * b) := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) s).mul_const b)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hb _) (exp_pos _).le
  unfold residual
  refine (abs_sub _ _).trans (add_le_add (hb s) ?_)
  rw [abs_mul, abs_of_pos (by positivity : 0 < (a + r) * exp (r * s))]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_
  rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hr), neg_mul, exp_neg]
  field_simp

private theorem discounted_integrable (hr : 0 < r) (hg : Measurable g)
    (hb : ∀ x, |g x| ≤ b) (hz : ∀ x < 0, g x = 0) :
    Integrable (fun x ↦ exp (-r * x) * g x) := by
  have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).mul_bdd
    hg.aestronglyMeasurable (c := b) (ae_of_all _ fun x ↦ by simpa using hb x)
  refine (integrable_indicator_iff measurableSet_Ioi |>.mpr hi).congr ?_
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · simp [Set.indicator, hz _ h]
  · simp [Set.indicator, h]

private theorem integrate_tail (a r : ℝ) (hd : 0 < a + r)
    (hi : Integrable (fun x ↦ exp (-r * x) * g x)) (s : ℝ) :
    (a + r) * (∫ x in Set.Iic s, exp ((a + r) * x) *
        ∫ y in Set.Ioi x, exp (-r * y) * g y) =
      (∫ y in Set.Iic s, exp (a * y) * g y) +
        exp ((a + r) * s) * ∫ y in Set.Ioi s, exp (-r * y) * g y := by
  let f (x y : ℝ) := Set.indicator (Set.Ioi x)
    (fun z ↦ exp ((a + r) * x) * (exp (-r * z) * g z)) y
  have hf : Integrable (Function.uncurry f) ((volume.restrict (Set.Iic s)).prod volume) :=
    ((integrableOn_exp_mul_Iic hd s).mul_prod hi).indicator
      (measurableSet_lt measurable_fst measurable_snd)
  have h₁ (x : ℝ) : (∫ y, f x y) = exp ((a + r) * x) *
      ∫ y in Set.Ioi x, exp (-r * y) * g y := by
    unfold f
    rw [integral_indicator measurableSet_Ioi, integral_const_mul]
  have h₂ (y : ℝ) : (a + r) * (∫ x in Set.Iic s, f x y) =
      exp ((a + r) * min y s) * (exp (-r * y) * g y) := by
    have he : (fun x ↦ f x y) = (Set.Iio y).indicator
        (fun x ↦ exp ((a + r) * x) * (exp (-r * y) * g y)) := by
      funext x
      simp [f, Set.indicator]
    change (a + r) * (∫ x in Set.Iic s, (fun z ↦ f z y) x) = _
    rw [he, integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio,
      Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Iic, integral_mul_const,
      integral_exp_mul_Iic hd]
    field_simp
  have hF : Integrable (fun y ↦ (a + r) * ∫ x in Set.Iic s, f x y) :=
    hf.integral_prod_right.const_mul _
  conv_lhs => arg 2; arg 2; ext x; rw [← h₁]
  rw [integral_integral_swap hf, ← integral_const_mul, ← integral_add_compl
    (measurableSet_Iic (a := s)) hF, Set.compl_Iic,
    ← integral_const_mul]
  apply congrArg₂ (· + ·)
  · apply setIntegral_congr_fun measurableSet_Iic
    intro y hy
    dsimp only
    rw [h₂, min_eq_left hy, ← mul_assoc, ← exp_add, show (a + r) * y + -r * y = a * y by ring]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    rw [h₂, min_eq_right (Set.mem_Ioi.mp hy).le]

private theorem exponential_shift (ha : 0 < a) (f : ℝ → ℝ) (s : ℝ) :
    (∫ x, f (s - x) ∂expMeasure a) =
      a * exp (-(a * s)) * ∫ y in Set.Iic s, exp (a * y) * f y := by
  rw [integral_expMeasure_eq_setIntegral ha, integral_Iic_eq_integral_Iio,
    ← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
    ← integral_sub_left_eq_self _ volume s, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x < s
  · simp only [Set.indicator_of_mem (show s - x ∈ Set.Ioi 0 from sub_pos.mpr h),
      Set.indicator_of_mem (show x ∈ Set.Iio s from h), sub_sub_cancel]
    rw [show -(a * (s - x)) = -(a * s) + a * x by ring, exp_add]
    ring
  · simp [Set.indicator, h, sub_pos]

/-- At positive rates `a,r` with `m * a = a + r`, a bounded measurable profile zero
at negative ages satisfies the centering equation at every real age. The expectation
uses an exponential lifetime of rate `a`. -/
public theorem residual_centered (ha : 0 < a) (hr : 0 < r) {m : ℝ} (hm : m * a = a + r)
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ b) (hz : ∀ x < 0, g x = 0) (s : ℝ) :
    g s - residual a r g s +
      m * (∫ x, residual a r g (s - x) ∂expMeasure a) = 0 := by
  let F (x : ℝ) := ∫ y in Set.Ioi x, exp (-r * y) * g y
  have hp := integrableOn_exp_mul_Iic ha s
  have hi := hp.mul_bdd hg.aestronglyMeasurable (c := b) (ae_of_all _ fun x ↦ by simpa using hb x)
  have hj := hp.mul_bdd (measurable_residual hg a r).aestronglyMeasurable
    (c := b + (a + r) * b / r) (ae_of_all _ fun x ↦ by simpa using abs_residual_le ha hr hb x)
  have hc (x : ℝ) : exp (a * x) * g x - exp (a * x) * residual a r g x =
      (a + r) * (exp ((a + r) * x) * F x) := by
    rw [residual, add_mul a r x, exp_add]
    unfold F
    ring
  have ht := integrate_tail a r (add_pos ha hr) (discounted_integrable hr hg hb hz) s
  rw [← integral_const_mul] at ht
  simp_rw [← show ∀ x, exp (a * x) * g x - exp (a * x) * residual a r g x =
      (a + r) * (exp ((a + r) * x) * ∫ y in Set.Ioi x, exp (-r * y) * g y) from hc] at ht
  rw [integral_sub hi hj] at ht
  have he : (∫ x in Set.Iic s, exp (a * x) * residual a r g x) =
      -(exp ((a + r) * s) * F s) := by unfold F; linarith
  rw [exponential_shift ha, he, ← mul_assoc, ← mul_assoc, hm, residual]
  rw [add_mul a r s, exp_add, exp_neg]
  change g s - (g s - (a + r) * exp (r * s) * F s) + _ = 0
  field_simp
  ring

end

end Domains.Biology.CancerGenomics.PopulationSpectrumLimits
