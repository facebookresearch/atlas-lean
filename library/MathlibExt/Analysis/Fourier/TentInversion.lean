/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import MathlibExt.Analysis.Complex.ValueDistribution.StarMapComparison
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertical inversion for the tent function

The bilateral Laplace transform of a tent is nonnegative on the imaginary axis
and decays quadratically in vertical strips. Ordinary Fourier inversion recovers
the tent from a vertical integral on any line.
-/

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real FourierTransform

namespace MetaMathlibExt.Tent

variable {a u : ℝ} {z : ℂ}

/-- The triangular function of height one and half-width `a`, for `a > 0`. -/
@[expose] public noncomputable def tent (a u : ℝ) : ℝ := max 0 (1 - |u| / a)

/-- The bilateral Laplace transform of the tent of half-width `a > 0`. -/
@[expose] public noncomputable def kernel (a : ℝ) (z : ℂ) : ℂ :=
  ∫ u in -a..a, (tent a u : ℂ) * exp (z * u)

/-- The transform with the exponential factor for inversion at `v`. -/
@[expose] public noncomputable def weight (a v : ℝ) (z : ℂ) : ℂ :=
  kernel a z * exp (z * v)

/-- For each real `a`, `tent a` is continuous on the real line. -/
@[fun_prop] public theorem continuous_tent (a : ℝ) : Continuous (tent a) := by
  unfold tent
  fun_prop

/-- For any real `a` and `u`, `tent a u` is nonnegative. -/
public theorem tent_nonneg (a u : ℝ) : 0 ≤ tent a u := le_max_left _ _

private theorem tent_eq_symmetric (ha : 0 < a) : tent a = ValueDistribution.tent a a := by
  funext u
  rw [tent, ValueDistribution.tent, ← sub_neg_eq_add, min_sub_sub_left, max_comm (-(u / a)),
    ← abs_eq_max_neg, abs_div, abs_of_pos ha]

/-- For `a > 0`, the tent is bounded above by one on the real line by the equal-width case
of `ValueDistribution.tent_le_one`. -/
public theorem tent_le_one (ha : 0 < a) (u : ℝ) : tent a u ≤ 1 := by
  rw [tent_eq_symmetric ha]
  exact ValueDistribution.tent_le_one ha ha u

/-- The value of `tent a` at zero is one for every real `a`. -/
@[simp] public theorem tent_zero (a : ℝ) : tent a 0 = 1 := by simp [tent]

@[simp] private theorem tent_neg (a u : ℝ) : tent a (-u) = tent a u := by simp [tent]

/-- For `a > 0`, the tent vanishes at every `u` with `a ≤ |u|`. -/
public theorem tent_eq_zero (ha : 0 < a) (h : a ≤ |u|) : tent a u = 0 :=
  max_eq_left (sub_nonpos.mpr ((le_div_iff₀ ha).mpr (by simpa using h)))

private theorem tent_right (ha : 0 < a) (hu : u ∈ uIcc 0 a) : tent a u = 1 - u / a := by
  rw [uIcc_of_le ha.le] at hu
  rw [tent_eq_symmetric ha]
  exact ValueDistribution.tent_of_nonneg ha ha hu.1 hu.2

/-- For `a > 0`, the integral of `tent a` from `0` to `a` is `a / 2`. -/
public theorem integral_tent_half (ha : 0 < a) : ∫ u in (0 : ℝ)..a, tent a u = a / 2 := by
  rw [intervalIntegral.integral_congr (g := fun u => 1 - u / a) (fun _ hu => tent_right ha hu),
    intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_id'.div_const a).intervalIntegrable _ _), intervalIntegral.integral_div,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

/-- For `a > 0`, the integral of `tent a` from `-a` to `a` is `a` by the equal-width case
of `ValueDistribution.integral_tent`. -/
public theorem integral_tent (ha : 0 < a) : ∫ u in -a..a, tent a u = a := by
  rw [tent_eq_symmetric ha, ValueDistribution.integral_tent ha ha, add_self_div_two]

/-- For `a > 0`, the tent transform takes the value `a` at zero. -/
public theorem kernel_zero (ha : 0 < a) : kernel a 0 = a := by
  simp only [kernel, zero_mul, exp_zero, mul_one, intervalIntegral.integral_ofReal,
    integral_tent ha]

private theorem integral_half (ha : 0 < a) (hz : z ≠ 0) :
    (∫ u in (0 : ℝ)..a, (tent a u : ℂ) * exp (z * u)) =
      (exp (z * a) - 1) / (a * z ^ 2) - 1 / z := by
  let F := fun u : ℝ => ((1 - (u : ℂ) / a) / z + 1 / (a * z ^ 2)) * exp (z * u)
  have hd (u : ℝ) (hu : u ∈ uIcc 0 a) :
      HasDerivAt F ((tent a u : ℂ) * exp (z * u)) u := by
    have h := (hasDerivAt_id' u).ofReal_comp
    have h' := (((((h.div_const (a : ℂ)).const_sub 1).div_const z).add_const
      (1 / (a * z ^ 2))).mul ((h.const_mul z).cexp))
    rw [tent_right ha hu, ofReal_sub, ofReal_one, ofReal_div]
    convert h' using 1
    rw [ofReal_one]
    have ha' := ofReal_ne_zero.mpr ha.ne'
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous (fun u : ℝ => (tent a u : ℂ) * exp (z * u))).intervalIntegrable _ _)]
  have ha' := ofReal_ne_zero.mpr ha.ne'
  simp only [F, div_self ha', sub_self, zero_div, zero_add, ofReal_zero, mul_zero, exp_zero,
    mul_one]
  ring

/-- For `a > 0` and `z ≠ 0`, the tent transform is
`(exp (z * a) + exp (-(z * a)) - 2) / (a * z ^ 2)`. -/
public theorem kernel_eq (ha : 0 < a) (hz : z ≠ 0) :
    kernel a z = (exp (z * a) + exp (-(z * a)) - 2) / (a * z ^ 2) := by
  let f := fun u : ℝ => (tent a u : ℂ) * exp (z * u)
  have hc : Continuous f := by unfold f; fun_prop
  have he := intervalIntegral.integral_comp_neg (a := 0) (b := a) f
  simp only [f, tent_neg, ofReal_neg, mul_neg, neg_zero, ← neg_mul] at he
  unfold kernel
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-a) 0)
    (hc.intervalIntegrable 0 a), ← he, integral_half ha (neg_ne_zero.mpr hz), integral_half ha hz,
    neg_mul, neg_sq]
  ring

private theorem differentiable_kernel (ha : 0 < a) : Differentiable ℂ (kernel a) := by
  have hc : Continuous (kernel a) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z : ℂ => fun u : ℝ => (tent a u : ℂ) * exp (z * u))
      (by unfold Function.uncurry; fun_prop) _ _
  have hd (w : ℂ) (hw : w ≠ 0) : DifferentiableAt ℂ (kernel a) w := by
    have h : DifferentiableAt ℂ (fun z : ℂ =>
        (exp (z * a) + exp (-(z * a)) - 2) / (a * z ^ 2)) w := by
      have ha' := ofReal_ne_zero.mpr ha.ne'
      fun_prop (disch := simp [ha', hw])
    exact h.congr_of_eventuallyEq ((eventually_ne_nhds hw).mono fun _ h' => kernel_eq ha h')
  intro w
  by_cases hw : w = 0
  · subst w
    exact (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (eventually_mem_nhdsWithin.mono fun z hz => hd z hz) hc.continuousAt).differentiableAt
  exact hd w hw

/-- For `a > 0` and any real `v`, the inversion weight `weight a v` is entire. -/
public theorem differentiable_weight (ha : 0 < a) (v : ℝ) : Differentiable ℂ (weight a v) :=
  (differentiable_kernel ha).mul (by fun_prop)

/-- For `a > 0` and real `t`, there exists a nonnegative real number equal to `kernel a (t * I)`. -/
public theorem kernel_imaginary (ha : 0 < a) (t : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ kernel a (t * I) = r := by
  by_cases ht : t = 0
  · exact ⟨a, ha.le, by simp [ht, kernel_zero ha]⟩
  refine ⟨(2 - 2 * Real.cos (t * a)) / (a * t ^ 2),
    div_nonneg (by linarith [Real.cos_le_one (t * a)]) (by positivity), ?_⟩
  rw [kernel_eq ha (mul_ne_zero (ofReal_ne_zero.mpr ht) I_ne_zero),
    mul_right_comm (t : ℂ) I, ← neg_mul, exp_mul_I, exp_mul_I, cos_neg, sin_neg, mul_pow, I_sq]
  push_cast
  ring

private theorem kernel_bound (ha : 0 < a) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re| ≤ R → ‖kernel a z‖ * (1 + |z.im|) ^ 2 ≤ C := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (R + 1)).exists_bound_of_continuousOn
    (differentiable_kernel ha).continuous.continuousOn
  let A := Real.exp (R * a)
  have hA : 0 < A := Real.exp_pos _
  refine ⟨max (4 * B) ((A + A + 2) / a * 4), lt_max_of_lt_right (by positivity), ?_⟩
  intro z hz
  rcases le_or_gt |z.im| 1 with hi | hi
  · apply le_max_of_le_left
    have h : ‖kernel a z‖ ≤ B := hB z (by
      rw [mem_closedBall, dist_zero_right]
      linarith [norm_le_abs_re_add_abs_im z])
    rw [mul_comm]
    exact mul_le_mul (by nlinarith [abs_nonneg z.im]) h (norm_nonneg _) (by norm_num)
  apply le_max_of_le_right
  have ht := abs_im_le_norm z
  have hz' : 0 < ‖z‖ := by linarith
  have h1 : ‖exp (z * a)‖ ≤ A := by
    rw [norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (abs_le.mp hz).2 ha.le)
  have h2 : ‖exp (-(z * a))‖ ≤ A := by
    rw [norm_exp, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, ← neg_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le.mpr (abs_le.mp hz).1) ha.le)
  rw [kernel_eq ha (norm_pos_iff.mp hz'), norm_div, norm_mul, norm_pow, norm_real,
    Real.norm_eq_abs, abs_of_pos ha]
  have hnum : ‖exp (z * a) + exp (-(z * a)) - 2‖ ≤ A + A + 2 :=
    (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add h1 h2)) (by norm_num))
  calc
    _ ≤ (A + A + 2) / (a * ‖z‖ ^ 2) * (2 * ‖z‖) ^ 2 := by gcongr; linarith
    _ = _ := by field_simp; ring

/-- For `a > 0` and real `v` and `R`, there exists `C > 0` such that whenever `|re z| ≤ R`,
`‖weight a v z‖ √(3 + |im z|) ≤ C (1 + |im z|)^(-3/2)`. -/
public theorem weight_bound (ha : 0 < a) (v : ℝ) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re| ≤ R →
      ‖weight a v z‖ * Real.sqrt (3 + |z.im|) ≤ C * (1 + |z.im|) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨B, hB, hb⟩ := kernel_bound ha R
  refine ⟨B * Real.exp (R * |v|) * 2, by positivity, ?_⟩
  intro z hz
  have hp : 0 < 1 + |z.im| := by positivity
  have hw : ‖exp (z * v)‖ ≤ Real.exp (R * |v|) := by
    rw [norm_exp, Real.exp_le_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    apply (le_abs_self _).trans
    rw [abs_mul]
    gcongr
  have hroot : Real.sqrt (3 + |z.im|) ≤ 2 * Real.sqrt (1 + |z.im|) := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt hp.le]
    exact ⟨by positivity, by linarith [abs_nonneg z.im]⟩
  have he : (1 + |z.im|) ^ (-(3 / 2 : ℝ)) =
      Real.sqrt (1 + |z.im|) / (1 + |z.im|) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hp]
    norm_num
  rw [weight, norm_mul, he]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hw (norm_nonneg _)) hroot
    (by positivity) (by positivity)).trans
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_right (hb z hz)
    (show 0 ≤ Real.exp (R * |v|) * 2 * Real.sqrt (1 + |z.im|) by positivity) using 1 <;> ring

/-- For `a > 0` and real `v` and `d`, the function `t ↦ ‖weight a v (d + t * I)‖ √(3 + |t|)`
is integrable on the real line. -/
public theorem integrable_weight_sqrt (ha : 0 < a) (v d : ℝ) :
    Integrable (fun t : ℝ => ‖weight a v (d + t * I)‖ * Real.sqrt (3 + |t|)) := by
  obtain ⟨C, _, hC⟩ := weight_bound ha v |d|
  have h := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2)
    (by norm_num)).const_mul C
  have hc := (differentiable_weight ha v).continuous
  apply h.mono' (by fun_prop)
  filter_upwards with t
  rw [Real.norm_of_nonneg (by positivity)]
  simpa [Real.norm_eq_abs] using hC (d + t * I) (by simp)

/-- For `a > 0` and real `v` and `d`, `t ↦ weight a v (d + t * I)` is integrable on `ℝ`. -/
public theorem integrable_weight (ha : 0 < a) (v d : ℝ) :
    Integrable (fun t : ℝ => weight a v (d + t * I)) := by
  have hc := (differentiable_weight ha v).continuous
  apply (integrable_weight_sqrt ha v d).mono' (by fun_prop)
  filter_upwards with t
  exact le_mul_of_one_le_right (norm_nonneg _)
    ((Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [abs_nonneg t]))

private theorem tilted_fourier (ha : 0 < a) (d y : ℝ) :
    𝓕 (fun u : ℝ => (tent a u : ℂ) * exp (d * (u : ℂ))) y =
      kernel a (d + ↑(-2 * π * y) * I) := by
  rw [Real.fourier_eq', kernel, intervalIntegral.integral_of_le (by linarith),
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    filter_upwards with u
    rw [smul_eq_mul, mul_left_comm, ← exp_add, Real.inner_apply]
    push_cast
    congr 2
    ring
  intro u hu
  have h : a ≤ |u| := by
    by_contra! h
    exact hu ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩
  simp [tent_eq_zero ha h]

/-- For `a > 0` and real `v` and `d`, the integral of `weight a v (d + t * I)` over real `t`
equals `2π` times `tent a v`. -/
public theorem integral_weight (ha : 0 < a) (v d : ℝ) :
    (∫ t : ℝ, weight a v (d + t * I)) = (2 * π : ℂ) * tent a v := by
  let f (u : ℝ) : ℂ := (tent a u : ℂ) * exp (d * (u : ℂ))
  have hc : Continuous f := by unfold f; fun_prop
  have hf : Integrable f := by
    have hs : Function.support f ⊆ Icc (-a) a := by
      intro u hu
      by_contra h
      have h' : a ≤ |u| := by
        by_contra! h'
        exact h ⟨(abs_lt.mp h').1.le, (abs_lt.mp h').2.le⟩
      exact hu (by simp [f, tent_eq_zero ha h'])
    exact (integrableOn_iff_integrable_of_support_subset hs).mp hc.integrableOn_Icc
  have ht : Integrable (𝓕 f) := by
    have he : 𝓕 f = fun y : ℝ => kernel a (d + ↑(-2 * π * y) * I) :=
      funext (tilted_fourier ha d)
    rw [he]
    apply (integrable_comp_mul_left_iff (fun t : ℝ => kernel a (d + t * I))
      (show -2 * π ≠ 0 by positivity)).mpr
    simpa [weight] using integrable_weight ha 0 d
  have h := congrFun (hc.fourierInv_fourier_eq hf ht) (-v)
  rw [Real.fourierInv_eq'] at h
  have he : (∫ y : ℝ, weight a v (d + ↑(-2 * π * y) * I)) =
      exp ((d : ℂ) * v) * f (-v) := by
    rw [← h, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    unfold f
    rw [tilted_fourier ha, weight, smul_eq_mul, Real.inner_apply, add_mul, exp_add]
    push_cast
    rw [show -2 * (π : ℂ) * y * I * v = 2 * π * (-v) * y * I by ring]
    ac_rfl
  rw [Measure.integral_comp_mul_left (fun t : ℝ => weight a v (d + t * I)),
    abs_inv, abs_mul, abs_of_pos Real.pi_pos, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    Complex.real_smul, ofReal_inv, ofReal_mul, ofReal_ofNat] at he
  have hpi : (2 * π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [← mul_inv_cancel_left₀ hpi (∫ t : ℝ, weight a v (d + t * I)), he]
  simp only [f, tent_neg, ofReal_neg, mul_neg, mul_left_comm (exp _), ← exp_add, add_neg_cancel,
    exp_zero, mul_one]

variable {F : ℂ → ℂ} {C d : ℝ}

/-- Let `a > 0` and `v` be real. If `t ↦ F (d + t * I)` is continuous on the real line with
`‖F (d + t * I)‖ ≤ C √(3 + |t|)` for all real `t`, its product with `weight a v (d + t * I)`
is integrable in `t`. -/
public theorem integrable_mul_weight (ha : 0 < a) (v : ℝ)
    (hc : Continuous (fun t : ℝ => F (d + t * I)))
    (hb : ∀ t : ℝ, ‖F (d + t * I)‖ ≤ C * Real.sqrt (3 + |t|)) :
    Integrable (fun t : ℝ => F (d + t * I) * weight a v (d + t * I)) := by
  have hw := (differentiable_weight ha v).continuous
  refine ((integrable_weight_sqrt ha v d).const_mul C).mono'
    (hc.mul (hw.comp (by fun_prop : Continuous (fun t : ℝ =>
      (d : ℂ) + t * I)))).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [norm_mul, mul_comm ‖weight _ _ _‖, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)

private theorem shift_integral (hd : 0 ≤ d)
    (hf : ∀ z : ℂ, z.re ∈ Icc 0 d → DifferentiableAt ℂ F z)
    (hb : ∀ z : ℂ, z.re ∈ Icc 0 d → ‖F z‖ ≤ C * (1 + |z.im|) ^ (-(3 / 2 : ℝ)))
    (h0 : Integrable (fun t : ℝ => F (t * I)))
    (h1 : Integrable (fun t : ℝ => F (d + t * I))) :
    (∫ t : ℝ, F (t * I)) = ∫ t : ℝ, F (d + t * I) := by
  let H := fun t : ℝ => ∫ x in (0 : ℝ)..d, F (x + t * I)
  have hH (t : ℝ) : ‖H t‖ ≤ C * (1 + |t|) ^ (-(3 / 2 : ℝ)) * |d - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hd] at hx
    simpa using hb (x + t * I) (by simpa using (Ioc_subset_Icc_self hx : x ∈ Icc 0 d))
  have hlim : Tendsto (fun t : ℝ => C * (1 + |t|) ^ (-(3 / 2 : ℝ)) * |d - 0|) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
      (tendsto_atTop_add_const_left _ 1 (tendsto_abs_atTop_atTop (G := ℝ)))
    simpa only [Function.comp_def, mul_zero, zero_mul] using (ht.const_mul C).mul_const |d - 0|
  have hl := squeeze_zero_norm hH hlim
  have hr := squeeze_zero_norm (f := fun t : ℝ => H (-t))
    (fun t => by simpa only [abs_neg] using hH (-t)) hlim
  have hrect (t : ℝ) :
      H (-t) - H t + I * (∫ y in -t..t, F (d + y * I)) - I * (∫ y in -t..t, F (y * I)) = 0 := by
    have h := integral_boundary_rect_eq_zero_of_differentiableOn F
      (↑(-t) * I) (d + t * I) (by
        intro z hz
        apply (hf z _).differentiableWithinAt
        simpa [uIcc_of_le hd] using (mem_reProdIm.mp hz).1)
    simpa [H, smul_eq_mul] using h
  have hv := (hr.sub hl).add
    ((intervalIntegral_tendsto_integral h1 tendsto_neg_atTop_atBot tendsto_id).const_mul I)
  have ht := hv.sub
    ((intervalIntegral_tendsto_integral h0 tendsto_neg_atTop_atBot tendsto_id).const_mul I)
  have he := tendsto_nhds_unique ht
    (tendsto_const_nhds.congr (fun t => (hrect t).symm))
  rw [sub_self, zero_add, sub_eq_zero] at he
  exact (mul_left_cancel₀ I_ne_zero he).symm

/-- Let `a > 0`, `v` be real, `d ≥ 0`, and `C > 0`. Suppose `F` is complex differentiable
at each point of `0 ≤ re z ≤ d` and `‖F z‖ ≤ C √(3 + |im z|)` throughout that strip.
The integrals of `F z * weight a v z` over real `t` at `z = t * I` and `z = d + t * I` agree. -/
public theorem integral_mul_weight_shift (ha : 0 < a) (v : ℝ) (hd : 0 ≤ d)
    (hf : ∀ z : ℂ, z.re ∈ Icc 0 d → DifferentiableAt ℂ F z)
    (hC : 0 < C) (hb : ∀ z : ℂ, z.re ∈ Icc 0 d → ‖F z‖ ≤ C * Real.sqrt (3 + |z.im|)) :
    (∫ t : ℝ, F (t * I) * weight a v (t * I)) =
      ∫ t : ℝ, F (d + t * I) * weight a v (d + t * I) := by
  obtain ⟨B, _, hB⟩ := weight_bound ha v d
  have hi (x : ℝ) (hx : x ∈ Icc 0 d) :
      Integrable (fun t : ℝ => F (x + t * I) * weight a v (x + t * I)) := by
    apply integrable_mul_weight (F := F) (C := C) ha
    · rw [continuous_iff_continuousAt]
      intro t
      exact (hf (x + t * I) (by simpa using hx)).continuousAt.comp
        (f := fun y : ℝ => (x : ℂ) + y * I)
        (by fun_prop : ContinuousAt (fun y : ℝ => (x : ℂ) + y * I) t)
    · intro t
      simpa using hb (x + t * I) (by simpa using hx)
  refine shift_integral (F := fun z => F z * weight a v z) (C := C * B) hd
    (fun z hz => (hf z hz).mul (differentiable_weight ha v z)) ?_
    (by simpa using hi 0 (left_mem_Icc.mpr hd)) (hi d (right_mem_Icc.mpr hd))
  intro z hz
  rw [norm_mul, mul_assoc C]
  apply (mul_le_mul_of_nonneg_right (hb z hz) (norm_nonneg _)).trans
  rw [mul_assoc, mul_comm (Real.sqrt _)]
  exact mul_le_mul_of_nonneg_left (hB z (by rw [abs_of_nonneg hz.1]; exact hz.2)) hC.le

end MetaMathlibExt.Tent
