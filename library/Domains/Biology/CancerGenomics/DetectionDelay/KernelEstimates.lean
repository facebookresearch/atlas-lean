/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.HeatKernelBounds
import MathlibExt.Analysis.Integration.LeibnizRectangle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Integrable estimates for a local heat potential

A Gaussian with twice the heat time absorbs the polynomial factors from differentiation.
The first derivative costs an inverse square root of the lag. For the second derivative,
separation of the support from the evaluation point gives a bound independent of the lag
after spatial integration.
-/

open MeasureTheory Real Set
open MathlibExt.Analysis.PDE.HeatKernel

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

variable {h δ : ℝ}

private theorem compare_kernel (hh : 0 < h) (z : ℝ) :
    heatKernel ℝ h z = √2 * exp (-(z ^ 2 / (8 * h))) * heatKernel ℝ (2 * h) z := by
  have h0 : 0 < √(4 * π * h) := by positivity
  rw [heatKernel_real, heatKernel_real, neg_div, Real.rpow_neg (by positivity),
    Real.rpow_neg (by positivity), ← sqrt_eq_rpow, ← sqrt_eq_rpow,
    show 4 * π * (2 * h) = 2 * (4 * π * h) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    show -z ^ 2 / (4 * h) = -(z ^ 2 / (8 * h)) + -z ^ 2 / (4 * (2 * h)) by ring,
    Real.exp_add]
  field_simp

private theorem decay (q : ℝ) (hq : 0 ≤ q) :
    exp (-q) ≤ 1 ∧ q * exp (-q) ≤ 1 ∧ q ^ 2 * exp (-q) ≤ 2 := by
  rw [Real.exp_neg]
  refine ⟨inv_le_one_of_one_le₀ (Real.one_le_exp hq), ?_, ?_⟩
  · rw [← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    linarith [Real.add_one_le_exp q]
  · have h := Real.pow_div_factorial_le_exp q hq 2
    norm_num [Nat.factorial] at h
    rw [← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    linarith

private theorem dx_bound (hh : 0 < h) (z : ℝ) :
    |heatKernelDx h z| ≤ 4 / √h * heatKernel ℝ (2 * h) z := by
  let q := z ^ 2 / (8 * h)
  have hq : 0 ≤ q := by unfold q; positivity
  have hx : |z| / (2 * h) ≤ (q + 1) / √h := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [div_pow, div_pow, sq_abs, Real.sq_sqrt hh.le]
    have he : z ^ 2 / (2 * h) ^ 2 = 2 * q / h := by unfold q; field_simp; ring
    rw [he]
    exact div_le_div_of_nonneg_right (by nlinarith) hh.le
  have h2 : √2 ≤ (2 : ℝ) := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hE : (q + 1) * exp (-q) ≤ 2 := by linarith [(decay q hq).1, (decay q hq).2.1]
  rw [heatKernelDx, abs_mul, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * h),
    abs_of_pos (heatKernel_pos hh z), compare_kernel hh]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (heatKernel_pos (by positivity) _).le
  calc
    _ ≤ (q + 1) / √h * (2 * exp (-q)) := mul_le_mul hx
      (mul_le_mul_of_nonneg_right h2 (exp_pos _).le) (by positivity) (by positivity)
    _ = (2 * ((q + 1) * exp (-q))) / √h := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

private theorem dxx_bound (hh : 0 < h) (hd : 0 < δ) {z : ℝ} (hz : δ ≤ |z|) :
    |heatKernelDxx h z| ≤ 72 / δ ^ 2 * heatKernel ℝ (2 * h) z := by
  let q := z ^ 2 / (8 * h)
  have hq : 0 ≤ q := by unfold q; positivity
  have hz' := pow_le_pow_left₀ hd.le hz 2
  rw [sq_abs] at hz'
  have hp : 0 < z ^ 2 := lt_of_lt_of_le (by positivity) hz'
  have he : |z ^ 2 / (4 * h ^ 2) - 1 / (2 * h)| ≤ (16 * q ^ 2 + 4 * q) / δ ^ 2 := by
    apply (abs_sub ..).trans
    rw [abs_of_nonneg (by positivity : 0 ≤ z ^ 2 / (4 * h ^ 2)),
      abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * h))]
    apply le_trans _ (div_le_div_of_nonneg_left (by positivity) (by positivity) hz')
    rw [le_div_iff₀ hp]
    exact le_of_eq (by unfold q; field_simp; ring)
  have h2 : √2 ≤ (2 : ℝ) := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [heatKernelDxx, abs_mul, abs_of_pos (heatKernel_pos hh z), compare_kernel hh, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (heatKernel_pos (by positivity) _).le
  calc
    _ ≤ (16 * q ^ 2 + 4 * q) / δ ^ 2 * (2 * exp (-q)) := mul_le_mul he
      (mul_le_mul_of_nonneg_right h2 (exp_pos _).le) (by positivity) (by positivity)
    _ = (32 * (q ^ 2 * exp (-q)) + 8 * (q * exp (-q))) / δ ^ 2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (by linarith [(decay q hq).2.1, (decay q hq).2.2]) (sq_nonneg _)

variable {a b x : ℝ}

/-- The heat kernel and the first two spatial kernels, paired with two functions.
For `j = false` use orders 0 and 1, and for `j = true` use orders 1 and 2. -/
def pairing (j : Bool) (h z f g : ℝ) :=
  if j then heatKernelDx h z * f + heatKernelDxx h z * g
  else heatKernel ℝ h z * f + heatKernelDx h z * g

/-- For `h > 0` and `δ > 0`, the factor in the Gaussian bound for both pairings
when the second datum vanishes for `|x-y| < δ`. -/
def kernelScale (δ h : ℝ) := 2 + 72 / δ ^ 2 + 4 / √h

private theorem pairing_bound (j : Bool) (hh : 0 < h) (hd : 0 < δ) {z f g : ℝ}
    (hz : g ≠ 0 → δ ≤ |z|) :
    |pairing j h z f g| ≤ (|f| + |g|) * kernelScale δ h * heatKernel ℝ (2 * h) z := by
  have hk := heatKernel_pos (show 0 < 2 * h by positivity) z
  have hu : |heatKernel ℝ h z| ≤ kernelScale δ h * heatKernel ℝ (2 * h) z := by
    rw [abs_of_pos (heatKernel_pos hh z), compare_kernel hh]
    apply mul_le_mul_of_nonneg_right _ hk.le
    have he := (decay (z ^ 2 / (8 * h)) (by positivity)).1
    have h2 : √2 ≤ (2 : ℝ) := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul h2 he (by positivity) (by norm_num)).trans
      (by unfold kernelScale; linarith [show 0 ≤ 72 / δ ^ 2 by positivity,
        show 0 ≤ 4 / √h by positivity])
  have hv : |heatKernelDx h z| ≤ kernelScale δ h * heatKernel ℝ (2 * h) z :=
    (dx_bound hh z).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) hk.le)
  have hw : |heatKernelDxx h z| * |g| ≤ kernelScale δ h * heatKernel ℝ (2 * h) z * |g| := by
    by_cases hg : g = 0
    · simp [hg]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (dxx_bound hh hd (hz hg)).trans (mul_le_mul_of_nonneg_right
      (by unfold kernelScale; linarith [show 0 ≤ 4 / √h by positivity]) hk.le)
  rw [mul_assoc, mul_comm (|f| + |g|), mul_add]
  unfold pairing
  split
  · exact (abs_add_le ..).trans (by
      rw [abs_mul, abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_right hv (abs_nonneg _)) hw)
  · exact (abs_add_le ..).trans (by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hv (abs_nonneg _)))

/-- A Gaussian pairing over a finite interval, with `j` selecting the undifferentiated
or spatially differentiated kernel pair. -/
def convolve (j : Bool) (a b h x : ℝ) (f g : ℝ → ℝ) :=
  ∫ y in a..b, pairing j h (x - y) (f y) (g y)

/-- For positive lag and separation, if on `[a,b]` the absolute values of the data
sum to at most `M ≥ 0` and the second datum vanishes for `|x-y| < δ`, both orders of
convolution are bounded by `M` times `kernelScale δ h`. -/
theorem convolve_bound (j : Bool) (hab : a ≤ b) (hh : 0 < h) (hd : 0 < δ)
    {M : ℝ} (hm : 0 ≤ M) {f g : ℝ → ℝ}
    (hb : ∀ y ∈ Icc a b, |f y| + |g y| ≤ M)
    (hz : ∀ y ∈ Icc a b, g y ≠ 0 → δ ≤ |x - y|) :
    |convolve j a b h x f g| ≤ M * kernelScale δ h := by
  have hp : 0 < 2 * h := by positivity
  have hi : Integrable (fun y => heatKernel ℝ (2 * h) (x - y)) :=
    (integrable_comp_sub_left _ _).mpr (integrable_heatKernel hp)
  have hc : 0 ≤ kernelScale δ h := by unfold kernelScale; positivity
  have h1 : (∫ y in a..b, heatKernel ℝ (2 * h) (x - y)) ≤ 1 := by
    rw [intervalIntegral.integral_of_le hab]
    apply (setIntegral_le_integral hi (ae_of_all _ fun _ => (heatKernel_pos hp _).le)).trans
    rw [integral_sub_left_eq_self (heatKernel ℝ (2 * h)), integral_heatKernel hp]
  rw [← Real.norm_eq_abs, convolve]
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun y =>
    M * kernelScale δ h * heatKernel ℝ (2 * h) (x - y)) hab ?_ ?_).trans ?_
  · filter_upwards with y hy
    rw [Real.norm_eq_abs]
    exact (pairing_bound j hh hd (hz y (Ioc_subset_Icc_self hy))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb y (Ioc_subset_Icc_self hy)) hc)
        (heatKernel_pos hp _).le)
  · exact (hi.const_mul _).intervalIntegrable
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_of_le_one_right (mul_nonneg hm hc) h1

variable {D t T : ℝ}

/-- For `D > 0`, `t ≤ T`, and any real `δ`, the scale at lag `D * (s - t)`
is integrable on `[t,T]`. Its use as a majorant requires positive separation. -/
theorem scale_integrable (hD : 0 < D) (δ : ℝ) (ht : t ≤ T) :
    IntervalIntegrable (fun s => kernelScale δ (D * (s - t))) volume t T := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T - t)
    (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
  have hi := h.comp_sub_right t
  rw [zero_add, sub_add_cancel] at hi
  apply IntervalIntegrable.congr _
    ((intervalIntegrable_const (c := 2 + 72 / δ ^ 2)).add (hi.const_mul (4 / √D)))
  rw [uIoc_of_le ht]
  intro s hs
  simp only [kernelScale]
  rw [Real.sqrt_mul hD.le, Real.sqrt_eq_rpow (s - t), div_mul_eq_div_div,
    Real.rpow_neg (sub_nonneg.mpr hs.1.le), div_eq_mul_inv (4 / √D)]


/-- Composing the heat kernel and its first two spatial derivatives with continuous
arguments on a set gives continuous functions there if the lag is positive. -/
theorem kernels_continuous {α : Type*} [TopologicalSpace α] {S : Set α} {u z : α → ℝ}
    (hu : ContinuousOn u S) (hz : ContinuousOn z S) (hp : ∀ p ∈ S, 0 < u p) :
    ContinuousOn (fun p => heatKernel ℝ (u p) (z p)) S ∧
      ContinuousOn (fun p => heatKernelDx (u p) (z p)) S ∧
      ContinuousOn (fun p => heatKernelDxx (u p) (z p)) S := by
  have hc : ContinuousOn (fun p => heatKernel ℝ (u p) (z p)) S := by
    simp_rw [heatKernel_real]
    exact ((hu.const_mul (4 * Real.pi)).rpow_const (fun p h =>
      Or.inl (mul_pos (by positivity) (hp p h)).ne')).mul
      (((hz.pow 2).neg.div (hu.const_mul 4)
        (fun p h => (mul_pos (by norm_num : (0 : ℝ) < 4) (hp p h)).ne')).rexp)
  have he (p) (h : p ∈ S) : 2 * u p ≠ 0 := (mul_pos (by norm_num) (hp p h)).ne'
  have h1 := hz.neg.div (hu.const_mul 2) he
  have h2 := (hz.pow 2).div ((hu.pow 2).const_mul 4)
    (fun p h => (mul_pos (by norm_num : (0 : ℝ) < 4) (pow_pos (hp p h) 2)).ne')
  have h3 := (continuousOn_const (c := (1 : ℝ))).div (hu.const_mul 2) he
  exact ⟨hc, h1.mul hc, (h2.sub h3).mul hc⟩

/-- The paired kernels are continuous wherever the lag is positive and both coefficients
and both arguments are continuous. -/
theorem pairing_continuous {α : Type*} [TopologicalSpace α] {S : Set α} (j : Bool)
    {u z f g : α → ℝ} (hu : ContinuousOn u S) (hz : ContinuousOn z S)
    (hp : ∀ p ∈ S, 0 < u p) (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun p => pairing j (u p) (z p) (f p) (g p)) S := by
  obtain ⟨h0, h1, h2⟩ := kernels_continuous hu hz hp
  cases j
  · exact (h0.mul hf).add (h1.mul hg)
  · exact (h1.mul hf).add (h2.mul hg)

/-- At positive lag, differentiating the order-zero pairing over `[a,b]` with continuous
data gives the order-one pairing. -/
theorem convolve_deriv (hab : a ≤ b) (hh : 0 < h) (x : ℝ) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    HasDerivAt (fun z => convolve false a b h z f g) (convolve true a b h x f g) x := by
  let F := fun j y z => pairing j h (z - y) (f y) (g y)
  have hc (j : Bool) : ContinuousOn (Function.uncurry (F j)) (Icc a b ×ˢ Icc (x - 1) (x + 1)) :=
    pairing_continuous j continuousOn_const (continuous_snd.sub continuous_fst).continuousOn
      (fun _ _ => hh) (hf.comp continuous_fst.continuousOn fun _ hp => hp.1)
      (hg.comp continuous_fst.continuousOn fun _ hp => hp.1)
  have hd (y : ℝ) (_hy : y ∈ Icc a b) (z : ℝ) (_hz : z ∈ Icc (x - 1) (x + 1)) :
      HasDerivWithinAt (F false y) (F true y z) (Icc (x - 1) (x + 1)) z := by
    have e := (hasDerivAt_id' z).sub_const y
    have h1 := (hasDerivAt_heatKernel_space h (z - y)).comp z e
    have h2 := (hasDerivAt_heatKernelDx_space hh (z - y)).comp z e
    simpa [F, pairing, Function.comp_def] using!
      ((h1.mul_const (f y)).add (h2.mul_const (g y))).hasDerivWithinAt
        (s := Icc (x - 1) (x + 1))
  exact (intervalIntegral.hasDerivWithinAt_integral_on_rectangle hab (hc false) (hc true)
    hd (show x ∈ Icc (x - 1) (x + 1) by constructor <;> linarith)).hasDerivAt
      (Icc_mem_nhds (by linarith) (by linarith))

end

end Domains.Biology.CancerGenomics.DetectionDelay
