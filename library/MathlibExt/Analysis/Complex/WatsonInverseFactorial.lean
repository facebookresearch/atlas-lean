/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import MathlibExt.Analysis.SpecialFunctions.Gamma.BetaIntegralDecay

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import MathlibExt.Analysis.MellinInversePowerOfLinear
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Watson's inverse factorial series

The Borel series converges on its coefficient disk. In the sector its continuation is an
inverse Laplace integral: subtract the constant and simple-pole terms of the asymptotic
expansion, then integrate the remainder on a vertical line in the variable `s = zt`.
Moving this line far to the right recovers the Borel series, term by term, using the
inverse Mellin moments. Moving it toward the imaginary axis gives subexponential growth
on bounded horizontal strips. On the positive real axis Fourier inversion recovers `f`.

After `t = -M log (1-u)`, Cauchy's estimate for the transformed density and the complex
beta integral give a single coefficient sequence, absolutely convergent throughout the
right half-plane.
-/

open MeasureTheory Set Filter Metric
open scoped Topology NNReal ENNReal FourierTransform

namespace MetaMathlibExt

/-! ### The beta moments and their absolute convergence -/

private noncomputable def kernel (s : ℂ) (k : ℕ) (u : ℝ) : ℂ :=
  (u : ℂ) ^ k * ((1 - u : ℝ) : ℂ) ^ s

private theorem kernel_norm {s : ℂ} (hs : s.re ≠ 0) (k : ℕ) {u : ℝ} (hu : u ∈ Icc 0 1) :
    ‖kernel s k u‖ = u ^ k * (1 - u) ^ s.re := by
  rw [kernel, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1,
    Complex.norm_cpow_eq_rpow_re_of_nonneg (sub_nonneg.mpr hu.2) hs]

private theorem kernel_integrable {s : ℂ} (hs : -1 < s.re) (k : ℕ) :
    IntervalIntegrable (kernel s k) volume 0 1 := by
  have hk : 0 < ((k : ℂ) + 1).re := by simp only [Complex.add_re, Complex.natCast_re,
                                                   Complex.one_re]; positivity
  have hs' : 0 < (s + 1).re := by simpa using (show 0 < s.re + 1 by linarith)
  change IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ k * ((1 - u : ℝ) : ℂ) ^ s) volume 0 1
  simpa only [add_sub_cancel_right, Complex.cpow_natCast, Complex.ofReal_sub,
    Complex.ofReal_one] using Complex.betaIntegral_convergent hk hs'

private theorem kernel_integral {s : ℂ} (hs : -1 < s.re) (k : ℕ) :
    (∫ u in (0 : ℝ)..1, kernel s k u) =
      (k.factorial : ℂ) / ∏ j ∈ Finset.range (k + 1), (s + ((j + 1 : ℕ) : ℂ)) := by
  have hb : (∫ u in (0 : ℝ)..1, kernel s k u) =
      Complex.betaIntegral ((k : ℂ) + 1) (s + 1) := by
    simp only [Complex.betaIntegral, add_sub_cancel_right, Complex.cpow_natCast, kernel,
      Complex.ofReal_sub, Complex.ofReal_one]
  have hs' : 0 < (s + 1).re := by simpa using (show 0 < s.re + 1 by linarith)
  rw [hb, Complex.betaIntegral_symm (s + 1) ((k : ℂ) + 1)]
  simpa [Nat.cast_add, add_assoc, add_comm, add_left_comm] using
    Complex.betaIntegral_eval_nat_add_one_right hs' k

private theorem summable_kernel_moments {s : ℂ} (hs : 0 < s.re) {d C : ℝ}
    (hd : d < s.re) {c : ℕ → ℂ} (hc : ∀ᶠ k : ℕ in atTop, ‖c k‖ ≤ C * (k : ℝ) ^ d) :
    Summable fun k => ∫ u in (0 : ℝ)..1, ‖c k * kernel s k u‖ := by
  have hp := Real.summable_nat_rpow.mpr (show d - (s.re + 1) < -1 by linarith)
  refine (hp.mul_left (C * Real.Gamma (s.re + 1))).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hc, eventually_ge_atTop 1] with k hk hk1
  have hkp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hG : 0 ≤ Real.Gamma (s.re + 1) := (Real.Gamma_pos_of_pos (by linarith)).le
  have hint : (∫ u in (0 : ℝ)..1, ‖c k * kernel s k u‖) =
      ‖c k‖ * ∫ u in (0 : ℝ)..1, u ^ k * (1 - u) ^ s.re := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    exact (norm_mul _ _).trans (congrArg (‖c k‖ * ·) (kernel_norm hs.ne' k hu))
  have hnon : 0 ≤ ∫ u in (0 : ℝ)..1, ‖c k * kernel s k u‖ :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hnon, hint]
  calc
    _ ≤ ‖c k‖ * ((k : ℝ) ^ (-(s.re + 1)) * Real.Gamma (s.re + 1)) :=
      mul_le_mul_of_nonneg_left (intervalIntegral_pow_mul_one_sub_rpow_le k hk1 hs.le)
        (norm_nonneg _)
    _ ≤ (C * (k : ℝ) ^ d) * ((k : ℝ) ^ (-(s.re + 1)) * Real.Gamma (s.re + 1)) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by simp only [Real.rpow_sub hkp, Real.rpow_neg hkp.le]; ring

private theorem kernel_expansion {s : ℂ} (hs : 0 < s.re) {d C : ℝ} (hd : d < s.re)
    {c : ℕ → ℂ} (hc : ∀ᶠ k : ℕ in atTop, ‖c k‖ ≤ C * (k : ℝ) ^ d) (g : ℝ → ℂ)
    (hg : ∀ u ∈ Ioo (0 : ℝ) 1, HasSum (fun k => c k * (u : ℂ) ^ k) (g u)) :
    let term := fun k => c k * (k.factorial : ℂ) /
      ∏ j ∈ Finset.range (k + 1), (s + ((j + 1 : ℕ) : ℂ))
    Summable (fun k => ‖term k‖) ∧
      HasSum term (∫ u in (0 : ℝ)..1, g u * ((1 - u : ℝ) : ℂ) ^ s) := by
  intro term
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let F (k : ℕ) (u : ℝ) := c k * kernel s k u
  have hi (k : ℕ) : Integrable (F k) μ := ((kernel_integrable (by linarith) k).1.const_mul _)
  have hsn : Summable fun k => ∫ u, ‖F k u‖ ∂μ := by
    simpa only [μ, F, intervalIntegral.integral_of_le zero_le_one] using
      summable_kernel_moments hs hd hc
  have he (k : ℕ) : (∫ u, F k u ∂μ) = term k := by
    change (∫ u in Ioc (0 : ℝ) 1, c k * kernel s k u) = _
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      kernel_integral (by linarith)]
    dsimp only [term]
    ring
  constructor
  · apply hsn.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro k
    rw [← he]
    exact norm_integral_le_integral_norm _
  · have ht := hasSum_integral_of_summable_integral_norm hi hsn
    simp only [he] at ht
    convert ht using 1
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply integral_congr_ae
    have hue : ∀ᵐ u ∂μ, u ∈ Ioo (0 : ℝ) 1 := by
      change ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) 1), _
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hue] with u hu
    have h := ((hg u hu).mul_right (((1 - u : ℝ) : ℂ) ^ s)).tsum_eq
    simpa only [F, kernel, mul_assoc] using h.symm

private theorem expansion_of_weighted_integral (f : ℂ → ℂ) (a₀ : ℂ) {M : ℝ} (hM : 0 ≤ M)
    (w : ℂ) (hw : 0 ≤ w.re) (g : ℝ → ℂ) (c : ℕ → ℂ)
    (hg : ∀ u ∈ Ioo (0 : ℝ) 1, HasSum (fun k => c k * (u : ℂ) ^ k) (g u))
    (hc : ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, ‖c k‖ ≤ C * (k : ℝ) ^ (w.re + ε))
    (hint : ∀ z : ℂ, 0 < z.re →
      (∫ u in (0 : ℝ)..1, g u * ((1 - u : ℝ) : ℂ) ^ ((M : ℂ) * z + w)) = f z - a₀) :
    ∃ b : ℕ → ℂ, ∀ z : ℂ, 0 < z.re →
      Summable (fun k : ℕ => ‖b (k + 1) /
        ∏ j ∈ Finset.range (k + 1), ((M : ℂ) * z + w + ((j + 1 : ℕ) : ℂ))‖) ∧
      HasSum (fun k : ℕ => b (k + 1) /
        ∏ j ∈ Finset.range (k + 1), ((M : ℂ) * z + w + ((j + 1 : ℕ) : ℂ))) (f z - b 0) := by
  rcases hM.eq_or_lt with rfl | hM
  · refine ⟨fun k => if k = 0 then f 1 else 0, fun z hz => ?_⟩
    have h1 := hint z hz
    have h2 := hint 1 (by simp)
    simp only [Complex.ofReal_zero, zero_mul, zero_add] at h1 h2
    have hfz : f z = f 1 := sub_left_injective (h1.symm.trans h2)
    refine ⟨by simp, by simp [hfz]⟩
  refine ⟨fun | 0 => a₀ | k + 1 => c k * k.factorial, ?_⟩
  intro z hz
  have hp := mul_pos hM hz
  have hre : ((M : ℂ) * z + w).re = M * z.re + w.re := by simp [Complex.mul_re]
  obtain ⟨C, hC⟩ := hc (M * z.re / 2) (by linarith)
  simpa only [hint z hz] using kernel_expansion (s := (M : ℂ) * z + w)
    (by rw [hre]; linarith) (by rw [hre]; linarith : w.re + M * z.re / 2 < _) hC g hg

/-! ### Geometry of the logarithmic image of the disk -/

private theorem disk_radial {x y q : ℝ} (hy : |y| ≤ Real.pi / 2)
    (h : Real.exp (-x) ≤ 2 * Real.cos y) (hq : q ∈ Icc (0 : ℝ) 1) :
    Real.exp (-(q * x)) ≤ 2 * Real.cos (q * y) := by
  have he := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-x))
    (sub_nonneg.mpr hq.2) hq.1 (sub_add_cancel 1 q)
  have hc := strictConcaveOn_cos_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) by constructor <;> linarith [Real.pi_pos])
    (abs_le.mp hy) (sub_nonneg.mpr hq.2) hq.1 (sub_add_cancel 1 q)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero,
    Real.cos_zero, mul_one, mul_neg] at he hc
  linarith [mul_le_mul_of_nonneg_left h hq.1, hq.2]

private theorem disk_left {x y : ℝ} (hx : x ≤ 0) (hy : |y| ≤ Real.pi)
    (h : Real.exp (-x) ≤ 2 * Real.cos y) : x ^ 2 + y ^ 2 ≤ (Real.pi / 3) ^ 2 := by
  have key : ∀ y : ℝ, y ∈ Icc (0 : ℝ) (Real.pi / 2) → Real.exp (-x) ≤ 2 * Real.cos y →
      x ^ 2 + y ^ 2 ≤ (Real.pi / 3) ^ 2 := by
    intro y hy h
    let L := Real.pi / 3
    have hL : 0 < L := by dsimp [L]; positivity
    have hL1 : 1 ≤ L := by dsimp [L]; linarith [Real.pi_gt_three]
    let E := Real.exp (-x)
    have he : -x + 1 ≤ E := Real.add_one_le_exp _
    have he1 : 1 ≤ E := by linarith
    have hE : E ≤ 2 * Real.cos y := h
    have hyL : y ≤ L := by
      by_contra! hlt
      have hh := Real.strictAntiOn_cos
        (show L ∈ Icc 0 Real.pi from ⟨hL.le, by dsimp [L]; linarith [Real.pi_pos]⟩)
        (show y ∈ Icc 0 Real.pi from ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩) hlt
      rw [show Real.cos L = 1 / 2 from Real.cos_pi_div_three] at hh
      linarith
    have hq0 : 0 ≤ y / L := div_nonneg hy.1 hL.le
    have hq1 : y / L ≤ 1 := (div_le_one hL).mpr hyL
    have hs := strictConcaveOn_sin_Icc.concaveOn.2
      (show (0 : ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
      (show Real.pi / 6 ∈ Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
      (sub_nonneg.mpr hq1) hq0 (sub_add_cancel 1 (y / L))
    simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero, Real.sin_pi_div_six] at hs
    rw [show y / L * (Real.pi / 6) = y / 2 by dsimp [L]; field_simp; ring] at hs
    have hxsmall : -x / L ≤ E - 1 := by
      apply (div_le_iff₀ hL).mpr
      linarith [mul_le_mul_of_nonneg_left hL1 (show 0 ≤ E - 1 by linarith)]
    have hx2 := pow_le_pow_left₀ (div_nonneg (neg_nonneg.mpr hx) hL.le) hxsmall 2
    have hy2 := pow_le_pow_left₀ hq0 (show y / L ≤ 2 * Real.sin (y / 2) by linarith) 2
    have hcos : Real.cos y = 1 - 2 * Real.sin (y / 2) ^ 2 := by
      have ht := Real.cos_two_mul' (y / 2)
      rw [show 2 * (y / 2) = y by ring] at ht
      linarith [Real.sin_sq_add_cos_sq (y / 2)]
    have he2 := mul_le_mul_of_nonneg_left hE (by linarith : 0 ≤ E)
    rw [hcos] at he2
    have hxy : (x ^ 2 + y ^ 2) / L ^ 2 ≤ 1 := by
      rw [add_div, ← div_pow, ← div_pow]
      rw [neg_div, neg_sq] at hx2
      nlinarith [mul_nonneg (show 0 ≤ E - 1 by linarith) (sq_nonneg (Real.sin (y / 2)))]
    exact (div_le_one (sq_pos_of_pos hL)).mp hxy
  rcases le_or_gt |y| (Real.pi / 2) with hy2 | hy2
  · rw [← sq_abs y]; exact key |y| ⟨abs_nonneg _, hy2⟩ (by rwa [Real.cos_abs])
  · exfalso
    have hc : Real.cos |y| ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hy2.le (by linarith [Real.pi_pos])
    rw [Real.cos_abs] at hc
    linarith [Real.exp_pos (-x)]

private theorem log_disk_coordinates {u : ℂ} (hu : ‖u‖ < 1) :
    let v := -Complex.log (1 - u)
    |v.im| < Real.pi / 2 ∧ Real.exp (-v.re) ≤ 2 * Real.cos v.im := by
  intro v
  have hre : 0 < (1 - u).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm u]
  have hne : 1 - u ≠ 0 := fun e => by simp [e] at hre
  have harg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have hexp : Complex.exp (-v) = 1 - u := by simp [v, Complex.exp_log hne]
  have hsq : ‖1 - Complex.exp (-v)‖ ^ 2 < 1 := by
    simpa [hexp] using pow_lt_one₀ (norm_nonneg u) hu
      (by decide : (2 : ℕ) ≠ 0)
  have hsimp : ‖1 - Complex.exp (-v)‖ ^ 2 =
      1 - 2 * Real.exp (-v.re) * Real.cos v.im + Real.exp (-v.re) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_re, Complex.neg_re, Complex.neg_im,
      Real.cos_neg, Complex.sub_im, Complex.one_im, Complex.exp_im, Real.sin_neg]
    linear_combination Real.exp (-v.re) ^ 2 * Real.sin_sq_add_cos_sq v.im
  refine ⟨by simpa [v, Complex.log_im] using harg, ?_⟩
  rw [hsimp] at hsq
  have he := Real.exp_pos (-v.re)
  by_contra! hn
  nlinarith [mul_pos he (sub_pos.mpr hn)]

private theorem normalized_log_domain {R α : ℝ} (hR : 0 ≤ R) (hα : 0 ≤ α)
    (hα' : α < Real.pi / 2)
    (hcrit : 2 * Real.cos (R * Real.sin α) < Real.exp (-(R * Real.cos α)))
    {u : ℂ} (hu : ‖u‖ < 1) :
    let v := -Complex.log (1 - u)
    ‖v‖ < R ∨ |v.arg| < α := by
  intro v
  rcases hR.eq_or_lt with rfl | hR
  · exfalso; simp at hcrit
  rcases hα.eq_or_lt with rfl | hα
  · exfalso; simp at hcrit; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hR.le)]
  obtain ⟨hy, he⟩ := log_disk_coordinates hu
  change |v.im| < Real.pi / 2 at hy
  change Real.exp (-v.re) ≤ 2 * Real.cos v.im at he
  by_contra! hh
  have hr := hh.1
  have ha := hh.2
  have hpi := Real.pi_pos
  have hv : 0 < ‖v‖ := hR.trans_le hr
  have hcs := Real.cos_pos_of_mem_Ioo
    (show α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith, hα'⟩)
  have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hα.le (by linarith)
  have hcrit' : 1 / 2 > Real.cos (R * Real.sin α) := by
    have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hR.le hcs.le))
    linarith
  have hy0 : Real.pi / 3 < R * Real.sin α := by
    by_contra! h
    have h' := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hR.le hsn)
      (by linarith : Real.pi / 3 ≤ Real.pi) h
    linarith [Real.cos_pi_div_three]
  by_cases hx : v.re ≤ 0
  · have h := disk_left hx (by linarith [Real.pi_pos]) he
    have hs : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hh' := mul_le_of_le_one_right hR.le (Real.sin_le_one α)
    nlinarith [sq_nonneg (‖v‖ - Real.pi / 3),
      mul_pos (by linarith : 0 < ‖v‖ - Real.pi / 3)
        (by linarith : 0 < ‖v‖ + Real.pi / 3)]
  · have harg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (lt_of_not_ge hx))
    let q := R / ‖v‖
    have hq : q ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hR.le hv.le, (div_le_one hv).mpr hr⟩
    have heq := disk_radial hy.le he hq
    have hxq : q * v.re ≤ R * Real.cos α := by
      calc q * v.re = R * Real.cos |v.arg| := by
             rw [Real.cos_abs, Complex.cos_arg (norm_pos_iff.mp hv)]; dsimp [q]; ring
           _ ≤ _ := mul_le_mul_of_nonneg_left
                (Real.cos_le_cos_of_nonneg_of_le_pi hα.le
                  (by linarith : |v.arg| ≤ Real.pi) ha) hR.le
    have hyq : R * Real.sin α ≤ q * |v.im| := by
      calc R * Real.sin α ≤ R * Real.sin |v.arg| := by
             apply mul_le_mul_of_nonneg_left _ hR.le
             exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) harg.le ha
           _ = q * |v.im| := by
             have hsabs : Real.sin |v.arg| = |Real.sin v.arg| := by
               rcases le_or_gt 0 v.arg with h | h
               · rw [abs_of_nonneg h,
                   abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h v.arg_le_pi)]
               · rw [abs_of_neg h, Real.sin_neg]
                 have hh := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h.le)
                   (le_of_lt (by linarith [Complex.neg_pi_lt_arg v] : -v.arg < Real.pi))
                 rw [Real.sin_neg] at hh
                 rw [abs_of_nonpos (by linarith)]
             rw [hsabs, Complex.sin_arg, abs_div, abs_of_pos hv]; dsimp [q]; ring
    have hys : q * |v.im| ≤ Real.pi := by
      have := mul_le_of_le_one_left (abs_nonneg v.im) hq.2
      linarith
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hR.le hsn) hys hyq
    rw [← abs_of_nonneg hq.1, ← abs_mul, Real.cos_abs] at hc
    linarith [Real.exp_le_exp.mpr (neg_le_neg hxq)]

/-! ### A holomorphic majorant for the circle means -/

private noncomputable def barrier (b : ℝ) (u : ℂ) :=
  Complex.exp (-(b : ℂ) * Complex.log (1 - u))

private theorem one_sub_slit {u : ℂ} (hu : ‖u‖ < 1) : 1 - u ∈ Complex.slitPlane := by
  left
  simp only [Complex.sub_re, Complex.one_re]
  linarith [Complex.re_le_norm u]

private theorem barrier_diff {u : ℂ} (hu : ‖u‖ < 1) (b : ℝ) : DifferentiableAt ℂ (barrier b) u := by
  have h := one_sub_slit hu
  unfold barrier
  fun_prop (disch := assumption)

private theorem barrier_majorizes {u : ℂ} (hu : ‖u‖ < 1) {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) :
    Real.cos (b * (Real.pi / 2)) * ‖1 - u‖ ^ (-b) ≤ (barrier b u).re := by
  have hre : 0 < (1 - u).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm u]
  have hn : 0 < ‖1 - u‖ := norm_pos_iff.mpr (fun e => by simp [e] at hre)
  have hy := (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)).le
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hb.1.le (abs_nonneg (1-u).arg))
    (show b * (Real.pi / 2) ≤ Real.pi by
      linarith [mul_le_of_le_one_left (show 0 ≤ Real.pi / 2 by positivity)
        hb.2.le, Real.pi_pos])
    (mul_le_mul_of_nonneg_left hy hb.1.le)
  rw [← abs_of_pos hb.1, ← abs_mul, Real.cos_abs] at hc
  rw [barrier, Complex.exp_re, Real.rpow_def_of_pos hn]
  simp only [neg_mul, Complex.neg_re, Complex.neg_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.log_im, Complex.log_re, Real.cos_neg]
  rw [mul_neg, mul_comm (Real.log _) b, mul_comm (Real.cos _)]
  simpa only [abs_of_pos hb.1] using mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

private theorem average_bound {g : ℂ → ℂ} (hg : ∀ z, ‖z‖ < 1 → DifferentiableAt ℂ g z)
    {C b d : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (hd : 0 ≤ d)
    (hbound : ∀ z, ‖z‖ < 1 → ‖g z‖ ≤ C * ‖1 - z‖ ^ (-(b + d)))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Real.circleAverage (fun z => ‖g z‖) 0 r ≤
      C / Real.cos (b * (Real.pi / 2)) * (1 - r) ^ (-d) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hbound 0 (by simp))
  let T := Real.cos (b * (Real.pi / 2))
  let K := C / T * (1 - r) ^ (-d)
  have hT : 0 < T := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [mul_pos hb.1 (half_pos Real.pi_pos), Real.pi_pos],
    by simpa using mul_lt_mul_of_pos_right hb.2 (half_pos Real.pi_pos)⟩
  have hK : 0 ≤ K := mul_nonneg (div_nonneg hC hT.le) (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _)
  have hKT : K * T = C * (1 - r) ^ (-d) := by dsimp [K]; field_simp
  have hsub (z : ℂ) (hz : z ∈ Metric.closedBall 0 r) : ‖z‖ < 1 :=
    (show ‖z‖ ≤ r by simpa using hz).trans_lt hr.2
  have hbg : DifferentiableOn ℂ (barrier b) (Metric.closedBall 0 r) := fun z hz =>
    (barrier_diff (hsub z hz) b).differentiableWithinAt
  have hbcont := hbg.continuousOn.mono Metric.sphere_subset_closedBall
  have hgcont : ContinuousOn g (Metric.sphere 0 r) := fun z hz =>
    (hg z (hsub _ (Metric.sphere_subset_closedBall hz))).continuousAt.continuousWithinAt
  have hbc : DiffContOnCl ℂ (barrier b) (Metric.ball 0 |r|) := by
    rw [abs_of_pos hr.1]
    exact (hbg.mono closure_ball_subset_closedBall).diffContOnCl
  have hav : Real.circleAverage (fun z => (barrier b z).re) 0 r = 1 := by
    change Real.circleAverage (⇑Complex.reCLM ∘ barrier b) 0 r = _
    rw [Complex.reCLM.circleAverage_comp_comm (hbcont.circleIntegrable hr.1.le), hbc.circleAverage]
    simp [barrier]
  have hh := Real.circleAverage_mono (hgcont.norm.circleIntegrable hr.1.le)
    ((continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hbcont)).circleIntegrable
      (f := fun z => K * (barrier b z).re) hr.1.le) (fun z hz => by
      rw [abs_of_pos hr.1] at hz
      have hz' := hsub z (Metric.sphere_subset_closedBall hz)
      have hzr : ‖z‖ = r := by simpa using hz
      have hpos := sub_pos.mpr hr.2
      have hzn : 1 - r ≤ ‖1 - z‖ := by simpa [hzr] using norm_sub_norm_le (1 : ℂ) z
      have hpos' := hpos.trans_le hzn
      have he := hbound z hz'
      rw [show -(b + d) = -d + -b by ring, Real.rpow_add hpos', ← mul_assoc] at he
      calc ‖g z‖ ≤ _ := he
           _ ≤ (C * (1 - r) ^ (-d)) * ‖1 - z‖ ^ (-b) :=
             mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
               (Real.rpow_le_rpow_of_nonpos hpos hzn (neg_nonpos.mpr hd)) hC)
               (Real.rpow_nonneg (norm_nonneg _) _)
           _ ≤ _ := by
             rw [← hKT, mul_assoc]
             exact mul_le_mul_of_nonneg_left (barrier_majorizes hz' hb) hK)
  have hmean : Real.circleAverage (fun z => K * (barrier b z).re) 0 r = K := by
    change Real.circleAverage (K • (fun z => (barrier b z).re)) 0 r = _
    rw [Real.circleAverage_smul, hav, smul_eq_mul, mul_one]
  rwa [hmean] at hh

private theorem disk_series {g : ℂ → ℂ} (hg : ∀ z, ‖z‖ < 1 → DifferentiableAt ℂ g z)
    (r : ℝ≥0) (hr : 0 < r) (h1 : (r : ℝ) < 1) :
    HasFPowerSeriesOnBall g (cauchyPowerSeries g 0 r) 0 (r : ℝ≥0∞) := by
  apply DifferentiableOn.hasFPowerSeriesOnBall _ hr
  intro z hz
  exact (hg z ((show ‖z‖ ≤ (r : ℝ) by simpa using hz).trans_lt h1)).differentiableWithinAt

private theorem disk_coefficients {g : ℂ → ℂ} (hg : ∀ z, ‖z‖ < 1 → DifferentiableAt ℂ g z)
    {a : ℝ} (ha : 0 ≤ a) (hbound : ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ z, ‖z‖ < 1 →
      ‖g z‖ ≤ C * ‖1 - z‖ ^ (-(a + 1 + η))) :
    ∃ c : ℕ → ℂ, (∀ z : ℂ, ‖z‖ < 1 → HasSum (fun k => c k * z ^ k) (g z)) ∧
      ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, ‖c k‖ ≤ C * (k : ℝ) ^ (a + ε) := by
  let half : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  let p := cauchyPowerSeries g 0 (half : ℝ)
  have heq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : p = cauchyPowerSeries g 0 r := by
    let s : ℝ≥0 := ⟨r, hr.1.le⟩
    exact (disk_series hg half (show 0 < (1 / 2 : ℝ) by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)).hasFPowerSeriesAt.eq_formalMultilinearSeries
      (disk_series hg s hr.1 hr.2).hasFPowerSeriesAt
  refine ⟨p.coeff, ?_, ?_⟩
  · intro z hz
    obtain ⟨r, hl, hu⟩ := exists_between hz
    have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨(norm_nonneg _).trans_lt hl, hu⟩
    let s : ℝ≥0 := ⟨r, hr.1.le⟩
    have hz' : z ∈ Metric.eball 0 (s : ℝ≥0∞) := by
      simpa only [mem_eball_zero_iff, eNorm_lt_coe] using (show ‖z‖₊ < s from hl)
    have hraw := (disk_series hg s hr.1 hr.2).hasSum hz'
    have hrs : (s : ℝ) = r := rfl
    rw [hrs, zero_add] at hraw
    rw [heq hr]
    have hterm (k : ℕ) : (cauchyPowerSeries g 0 r k fun _ => z) =
        (cauchyPowerSeries g 0 r).coeff k * z ^ k := by
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
    simp_rw [hterm] at hraw
    exact hraw
  · intro ε hε
    let t := min (ε / 2) (1 / 2)
    let b := 1 - t
    let d := a + ε
    have ht : 0 < t := lt_min (by linarith) (by norm_num)
    have htε : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hb : b ∈ Ioo (0 : ℝ) 1 := by
      dsimp [b]
      constructor <;> linarith [show t ≤ 1 / 2 from min_le_right _ _]
    have hd : 0 ≤ d := by dsimp [d]; linarith
    obtain ⟨C, hbound⟩ := hbound (ε - t) (sub_pos.mpr htε)
    have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hbound 0 (by simp))
    have hbd : b + d = a + 1 + (ε - t) := by dsimp [b, d]; ring
    let L := C / Real.cos (b * (Real.pi / 2))
    have hL : 0 ≤ L := div_nonneg hC (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [mul_pos hb.1 (half_pos Real.pi_pos), Real.pi_pos],
        by simpa using mul_le_mul_of_nonneg_right hb.2.le (half_pos Real.pi_pos).le⟩)
    refine ⟨L * 2 ^ d * Real.exp 1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hn : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    have hn0 : 0 < (k : ℝ) := by linarith
    let r := (k : ℝ) / (k + 1)
    have hr : r ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos hn0 (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
    have hmean := average_bound hg hb hd (by simpa only [hbd] using hbound) hr
    have hcauchy : ‖p.coeff k‖ ≤ Real.circleAverage (fun z => ‖g z‖) 0 r * r⁻¹ ^ k := by
      rw [heq hr]
      exact (show ‖(cauchyPowerSeries g 0 r).coeff k‖ ≤ ‖cauchyPowerSeries g 0 r k‖ by
        rw [FormalMultilinearSeries.coeff]
        simpa only [Pi.one_apply, norm_one, Finset.prod_const_one, mul_one] using
          (cauchyPowerSeries g 0 r k).le_opNorm (1 : Fin k → ℂ)).trans
        (by simpa only [Real.circleAverage_def, abs_of_pos hr.1, smul_eq_mul]
            using norm_cauchyPowerSeries_le g 0 r k)
    have hgeom : r⁻¹ ^ k ≤ Real.exp 1 := by
      have hr' : r⁻¹ = (k : ℝ)⁻¹ + 1 := by dsimp [r]; field_simp; ring
      rw [hr']
      calc _ ≤ (Real.exp ((k : ℝ)⁻¹)) ^ k :=
            pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
           _ = _ := by rw [← Real.exp_nat_mul, mul_inv_cancel₀ hn0.ne']
    have hr' : 1 - r = ((k : ℝ) + 1)⁻¹ := by dsimp [r]; field_simp; ring
    have hscale : (1 - r) ^ (-d) ≤ 2 ^ d * (k : ℝ) ^ d := by
      rw [hr', Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
        ← Real.mul_rpow (by norm_num) hn0.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hd
    calc ‖p.coeff k‖ ≤ _ := hcauchy
         _ ≤ (L * (1 - r) ^ (-d)) * r⁻¹ ^ k :=
              mul_le_mul_of_nonneg_right hmean (by positivity [hr.1])
         _ ≤ (L * (2 ^ d * (k : ℝ) ^ d)) * Real.exp 1 := by gcongr
         _ = _ := by ring

/-! ### The logarithmic substitution -/

private noncomputable def rescale (M : ℝ) (u : ℂ) := -(M : ℂ) * Complex.log (1 - u)

private noncomputable def density (φ : ℂ → ℂ) (M : ℝ) (w u : ℂ) :=
  (M : ℂ) * Complex.exp ((-w - 1) * Complex.log (1 - u)) * φ (rescale M u)

private theorem density_integral (φ : ℂ → ℂ) {M : ℝ} (hM : 0 < M) (w z : ℂ) :
    (∫ u in (0 : ℝ)..1, density φ M w u * ((1 - u : ℝ) : ℂ) ^ ((M : ℂ) * z + w)) =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * φ t := by
  let T (u : ℝ) := -M * Real.log (1 - u)
  have him : T '' Ioo (0 : ℝ) 1 = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos hM)
        (Real.log_neg (sub_pos.mpr hu.2) (by linarith [hu.1]))
    · intro ht
      have ht' : 0 < t := ht
      have hl : -t / M < 0 := div_neg_of_neg_of_pos (by linarith) hM
      refine ⟨1 - Real.exp (-t / M),
        ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr hl),
          by linarith [Real.exp_pos (-t / M)]⟩, ?_⟩
      dsimp [T]
      rw [sub_sub_cancel, Real.log_exp]
      field_simp
  have hinj : InjOn T (Ioo (0 : ℝ) 1) := by
    intro x hx y hy hxy
    have hl := mul_left_cancel₀ (neg_ne_zero.mpr hM.ne') (show -M * _ = -M * _ from hxy)
    have he := congrArg Real.exp hl
    rwa [Real.exp_log (sub_pos.mpr hx.2), Real.exp_log (sub_pos.mpr hy.2), sub_right_inj] at he
  have hj (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : HasDerivWithinAt T (M / (1 - u)) (Ioo 0 1) u := by
    have hh : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := (hasDerivAt_id u).const_sub 1
    convert ((hh.log (sub_pos.mpr hu.2).ne').const_mul (-M)).hasDerivWithinAt using 1
    ring
  have hchange := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hj hinj
    (fun t : ℝ => Complex.exp (-z * (t : ℂ)) * φ t)
  rw [him] at hchange
  rw [hchange, intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have h₀ := sub_pos.mpr hu.2
  let L : ℂ := (Real.log (1 - u) : ℂ)
  have hl : Complex.log (1 - (u : ℂ)) = L := by
    change _ = (Real.log (1 - u) : ℂ)
    rw [Complex.ofReal_log h₀.le, Complex.ofReal_sub, Complex.ofReal_one]
  have hc : Complex.exp (-L) = (((1 - u : ℝ) : ℂ))⁻¹ := by
    rw [Complex.exp_neg, show Complex.exp L = ((1 - u : ℝ) : ℂ) by
      dsimp [L]; rw [← Complex.ofReal_exp, Real.exp_log h₀]]
  have hT : (T u : ℂ) = -(M : ℂ) * L := by dsimp [T,L]; push_cast; rfl
  have hne : (((1-u : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr h₀.ne'
  have hpow : (((1 - u : ℝ) : ℂ)) ^ ((M : ℂ) * z + w) = Complex.exp (L * ((M : ℂ) * z + w)) := by
    rw [Complex.cpow_def_of_ne_zero hne, Complex.ofReal_sub, Complex.ofReal_one, hl]
  change density φ M w (u : ℂ) * (((1-u : ℝ) : ℂ) ^ ((M : ℂ) * z + w)) =
    |M / (1-u)| • (Complex.exp (-z * (T u : ℂ)) * φ (T u))
  rw [hpow, density, rescale, hl, abs_of_pos (div_pos hM h₀),
    Complex.real_smul, Complex.ofReal_div, hT]
  calc _ = (M : ℂ) * Complex.exp (((-w - 1) * L) + L * ((M : ℂ) * z + w)) * φ (-(M : ℂ) * L) := by
            rw [Complex.exp_add]; ring
       _ = _ := by
         rw [show ((-w - 1) * L) + L * ((M : ℂ) * z + w) = -L + -z * (-(M : ℂ) * L) by ring,
           Complex.exp_add, hc]; ring

private theorem density_bound {φ : ℂ → ℂ} {M : ℝ} (w : ℂ)
    (hstrip : ∀ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ u : ℂ, ‖u‖ < 1 →
      ‖φ (rescale M u)‖ ≤ C * Real.exp (ε * (rescale M u).re)) :
    ∀ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ u : ℂ, ‖u‖ < 1 →
      ‖density φ M w u‖ ≤ C * ‖1 - u‖ ^ (-(w.re + 1 + η)) := by
  intro η hη
  rcases eq_or_ne M 0 with hM0 | hM0
  · refine ⟨0, le_rfl, fun u _ => ?_⟩
    simp [density, hM0]
  have hMa : 0 < |M| := abs_pos.mpr hM0
  obtain ⟨C, hC, h⟩ := hstrip (η / |M|) (div_pos hη hMa)
  let B := |w.im| * (Real.pi / 2)
  let E := Real.exp (2 * η * Real.log 2)
  refine ⟨|M| * Real.exp B * (C * E), by positivity, ?_⟩
  intro u hu
  have hy := (log_disk_coordinates hu).1
  simp only [Complex.neg_im, Complex.log_im, abs_neg] at hy
  have hm : w.im * (1-u).arg ≤ B := (le_abs_self _).trans <| by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy.le (abs_nonneg _)
  have hn : 0 < ‖1-u‖ := norm_pos_iff.mpr
    (sub_ne_zero.mpr (fun he => by rw [← he, norm_one] at hu; exact lt_irrefl _ hu))
  have hn2 : ‖1 - u‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have he : (η / |M|) * (rescale M u).re ≤ -η * Real.log ‖1 - u‖ + 2 * η * Real.log 2 := by
    have hre : (rescale M u).re = -M * Real.log ‖1 - u‖ := by
      simp only [rescale, neg_mul, Complex.neg_re, Complex.re_ofReal_mul, Complex.log_re]
    have hl2 : Real.log ‖1 - u‖ ≤ Real.log 2 := Real.log_le_log hn hn2
    rw [hre]
    rcases lt_or_gt_of_ne hM0 with hneg | hpos
    · rw [abs_of_neg hneg, show η / -M * (-M * Real.log ‖1 - u‖) = η * Real.log ‖1 - u‖ by
        field_simp]
      nlinarith
    · rw [abs_of_pos hpos, show η / M * (-M * Real.log ‖1 - u‖) = -η * Real.log ‖1 - u‖ by
        field_simp]
      nlinarith [Real.log_pos one_lt_two]
  have hg : ‖φ (rescale M u)‖ ≤ (C * E) * Real.exp (-η * Real.log ‖1 - u‖) := by
    calc _ ≤ C * Real.exp ((η / |M|) * (rescale M u).re) := h u hu
      _ ≤ C * Real.exp (-η * Real.log ‖1 - u‖ + 2 * η * Real.log 2) := by gcongr
      _ = _ := by rw [Real.exp_add]; ring
  have hf : ((-w - 1) * Complex.log (1-u)).re ≤ (-w.re - 1) * Real.log ‖1-u‖ + B := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.log_re,
      Complex.sub_im, Complex.neg_im, Complex.one_im, sub_zero, Complex.log_im]; linarith
  rw [density, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp, Real.rpow_def_of_pos hn]
  calc _ ≤ (|M| * Real.exp ((-w.re - 1) * Real.log ‖1-u‖ + B)) *
            ((C * E) * Real.exp (-η * Real.log ‖1-u‖)) := by gcongr
       _ = _ := by
         rw [Real.exp_add]
         have ha : Real.log ‖1-u‖ * -(w.re + 1 + η) =
            (-w.re - 1) * Real.log ‖1-u‖ + -η * Real.log ‖1-u‖ := by ring
         rw [ha, Real.exp_add]; ring

private theorem expansion_of_borel (f φ : ℂ → ℂ) (a₀ : ℂ) {M : ℝ} (hM : 0 < M)
    (w : ℂ) (hw : 0 ≤ w.re)
    (hφ : ∀ u : ℂ, ‖u‖ < 1 → DifferentiableAt ℂ φ (rescale M u))
    (hstrip : ∀ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ u : ℂ, ‖u‖ < 1 →
      ‖φ (rescale M u)‖ ≤ C * Real.exp (ε * (rescale M u).re))
    (hlap : ∀ z : ℂ, 0 < z.re → (∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * φ t) = f z - a₀) :
    ∃ b : ℕ → ℂ, ∀ z : ℂ, 0 < z.re →
      Summable (fun k : ℕ => ‖b (k + 1) /
        ∏ j ∈ Finset.range (k + 1), ((M : ℂ) * z + w + ((j + 1 : ℕ) : ℂ))‖) ∧
      HasSum (fun k : ℕ => b (k + 1) /
        ∏ j ∈ Finset.range (k + 1), ((M : ℂ) * z + w + ((j + 1 : ℕ) : ℂ))) (f z - b 0) := by
  have hd (u : ℂ) (hu : ‖u‖ < 1) : DifferentiableAt ℂ (density φ M w) u := by
    have h := one_sub_slit hu
    have hlog : DifferentiableAt ℂ (fun v : ℂ => Complex.log (1 - v)) u := by
      fun_prop (disch := assumption)
    have ht : DifferentiableAt ℂ (rescale M) u := hlog.const_mul _
    exact (((hlog.const_mul (-w - 1)).cexp).const_mul (M : ℂ)).mul ((hφ _ hu).comp u ht)
  obtain ⟨c, hsum, hC⟩ := disk_coefficients hd hw (fun η hη =>
    let ⟨C, _, h⟩ := density_bound w hstrip η hη; ⟨C, h⟩)
  apply expansion_of_weighted_integral f a₀ hM.le w hw (fun u => density φ M w u) c _ hC
  · exact fun z hz => (density_integral φ hM w z).trans (hlap z hz)
  · intro u hu
    exact hsum u (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu.1] using hu.2)

/-! ### The Borel germ on the coefficient disk -/

private noncomputable def borelGerm (a : ℕ → ℂ) (t : ℂ) : ℂ :=
  ∑' n : ℕ, a (n+1) / n.factorial * t ^ n

private theorem borelGerm_spec (a : ℕ → ℂ) {A ρ : ℝ}
    (ha : ∀ n : ℕ, ‖a n‖ < A * ρ ^ n * n.factorial) {t : ℂ} (ht : ‖t‖ < 1 / ρ) :
    HasSum (fun n : ℕ => a (n + 1) / n.factorial * t ^ n) (borelGerm a t) ∧
      AnalyticAt ℂ (borelGerm a) t := by
  have hA : 0 < A := by simpa using (norm_nonneg _).trans_lt (ha 0)
  have hρ : 0 < ρ := by
    have h := (norm_nonneg _).trans_lt (ha 1)
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at h
    exact pos_of_mul_pos_right h hA.le
  obtain ⟨r, htr, hr⟩ := exists_between ht
  have hr0 := (norm_nonneg t).trans_lt htr
  have hq : ‖ρ * r‖ < 1 := by
    rw [Real.norm_of_nonneg (mul_nonneg hρ.le hr0.le), mul_comm]
    exact (lt_div_iff₀ hρ).mp hr
  let g (n : ℕ) := (A * ρ) * (((n : ℝ) + 1) * (ρ * r) ^ n)
  have hg : Summable g := by
    have h₁ := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hq
    have h₂ := summable_geometric_of_norm_lt_one hq
    exact ((h₁.add h₂).mul_left (A * ρ)).congr fun n => by dsimp [g]; ring
  have hbound (n : ℕ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) :
      ‖a (n+1) / n.factorial * z ^ n‖ ≤ g n := by
    have hzr : ‖z‖ ≤ r := (show ‖z‖ < r by simpa using hz).le
    have hn : 0 < (n.factorial : ℝ) := by positivity
    rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow]
    calc _ ≤ (A * ρ ^ (n + 1) * ((n + 1).factorial : ℝ) / n.factorial) * r ^ n :=
             mul_le_mul (div_le_div_of_nonneg_right (ha _).le hn.le)
               (pow_le_pow_left₀ (norm_nonneg _) hzr n) (by positivity) (by positivity)
         _ = _ := by simp only [g, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
                       Nat.cast_one, pow_succ, mul_pow]; field_simp
  have hmem : t ∈ ball (0 : ℂ) r := by simpa using htr
  refine ⟨(hg.of_norm_bounded (fun n => hbound n t hmem)).hasSum, ?_⟩
  exact (Complex.differentiableOn_tsum_of_summable_norm hg
    (fun n => (by fun_prop : Differentiable ℂ
        (fun z : ℂ => a (n+1) / n.factorial * z ^ n)).differentiableOn)
    isOpen_ball hbound).analyticOnNhd isOpen_ball t hmem

/-! ### Shifting a vertical contour under quadratic decay -/

private noncomputable def vert (x y : ℝ) : ℂ := (x : ℂ) + y * Complex.I

@[simp] private theorem vert_re (x y : ℝ) : (vert x y).re = x := by simp [vert]
@[simp] private theorem vert_im (x y : ℝ) : (vert x y).im = y := by simp [vert]

private theorem vert_shift {F : ℂ → ℂ} {a b C : ℝ}
    (hF : ∀ z : ℂ, z.re ∈ uIcc a b → DifferentiableAt ℂ F z)
    (hC : ∀ z : ℂ, z.re ∈ uIcc a b → ‖F z‖ ≤ C * (1 + z.im ^ 2)⁻¹) :
    (∫ y : ℝ, F (vert b y)) = ∫ y : ℝ, F (vert a y) := by
  have hi (x : ℝ) (hx : x ∈ uIcc a b) : Integrable fun y : ℝ => F (vert x y) := by
    have hc : Continuous (fun y : ℝ => F (vert x y)) := continuous_iff_continuousAt.mpr fun y =>
      (hF _ (by simpa using hx)).continuousAt.comp (by unfold vert; fun_prop)
    exact (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun y => by simpa using hC (vert x y) (by simpa using hx))
  let H (y : ℝ) := ∫ x : ℝ in a..b, F (vert x y)
  have hbnd (y : ℝ) : ‖H y‖ ≤ (C * (1 + y ^ 2)⁻¹) * |b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    simpa using hC (vert x y) (by simpa using uIoc_subset_uIcc hx)
  have hlim : Tendsto (fun y : ℝ => (C * (1 + y ^ 2)⁻¹) * |b-a|) atTop (𝓝 0) := by
    have h := tendsto_atTop_add_const_left atTop (1 : ℝ) (tendsto_pow_atTop (by decide : 2 ≠ 0))
    simpa using ((tendsto_inv_atTop_zero.comp h).const_mul C).mul_const |b-a|
  have hp := squeeze_zero_norm hbnd hlim
  have hm : Tendsto (fun y : ℝ => H (-y)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun y => by simpa using hbnd (-y)) hlim
  have hrect (y : ℝ) : Complex.I * ((∫ v : ℝ in -y..y, F (vert b v)) -
      ∫ v : ℝ in -y..y, F (vert a v)) = H y - H (-y) := by
    have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨a,-y⟩ ⟨b,y⟩
      (fun z hz => (hF z hz.1).differentiableWithinAt)
    dsimp only at he
    simp only [smul_eq_mul, Complex.ofReal_neg] at he
    dsimp only [H, vert]
    push_cast
    linear_combination he
  have hl := ((intervalIntegral_tendsto_integral (hi b right_mem_uIcc) tendsto_neg_atTop_atBot
    tendsto_id).sub (intervalIntegral_tendsto_integral (hi a left_mem_uIcc) tendsto_neg_atTop_atBot
    tendsto_id)).const_mul Complex.I
  have hh := tendsto_nhds_unique (hl.congr hrect) (hp.sub hm)
  simpa only [sub_self, mul_eq_zero, Complex.I_ne_zero, false_or, sub_eq_zero] using hh

private noncomputable def inverseLine (q : ℂ → ℂ) (c t : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℝ) • ∫ y : ℝ, Complex.exp ((t : ℂ) * vert c y) * q (vert c y)

private theorem inverseLine_moment {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    inverseLine (fun s => (s ^ (n + 1))⁻¹) c 1 = (n.factorial : ℂ)⁻¹ := by
  have h := mellinInv_inv_sub_pow_of_le_one (m := n+1) (a := 0) (σ := c) (by omega) hc
    (Real.exp_pos (-1)) (Real.exp_le_one_iff.mpr (by norm_num : (-1:ℝ) ≤ 0))
  simp only [mellinInv, Complex.ofReal_zero, sub_zero, neg_zero, Real.rpow_zero,
    Real.log_exp, abs_neg, abs_one, one_pow, one_mul, Nat.add_sub_cancel, one_div,
    Complex.ofReal_inv, Complex.ofReal_natCast, smul_eq_mul,
    MellinInversePowerOfLinear.ofReal_exp_cpow] at h
  simpa [inverseLine, vert, one_div] using h

/-! ### Regularizing the inverse transform -/

private def exterior (γ η : ℝ) : Set ℂ :=
  {s : ℂ | γ < ‖s‖ ∧ |s.arg| ≤ Real.pi / 2 + η}

private noncomputable def regularPart (f : ℂ → ℂ) (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  f s - a 0 - a 1 / s

private theorem regularPart_spec {f : ℂ → ℂ} {a : ℕ → ℂ} {R : ℕ → ℂ → ℂ}
    {γ η B σ : ℝ} (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    (hf : AnalyticOnNhd ℂ f {s : ℂ | 0 < s.re}) (hS : AnalyticOnNhd ℂ f (exterior γ η))
    (hasym : ∀ n s, s ∈ exterior γ η → f s = ∑ k ∈ Finset.range (n + 1), a k / s ^ k + R n s)
    (hb : ∀ n s, s ∈ exterior γ η → ‖R n s * s ^ (n + 1)‖ < B * σ ^ n * n.factorial) :
    let q := regularPart f a
    (∀ s : ℂ, 0 < s.re ∨ s ∈ exterior γ η → DifferentiableAt ℂ q s) ∧
    (∀ s ∈ exterior γ η, ‖q s‖ * ‖s‖ ^ 2 ≤ B * σ) ∧
    (∀ c : ℝ, 0 < c → ∃ K ≥ (0 : ℝ), ∀ s : ℂ, c ≤ s.re →
      ‖q s‖ * (1 + s.im ^ 2) ≤ K) := by
  intro q
  have hd (s : ℂ) (hs : 0 < s.re ∨ s ∈ exterior γ η) : DifferentiableAt ℂ q s := by
    have hs0 : s ≠ 0 := by
      rintro rfl; rcases hs with h | h
      · simp at h
      · exact (not_lt_of_ge hγ) (by simpa using h.1)
    have hf' : DifferentiableAt ℂ f s := (hs.elim (fun h => hf s h) (hS s)).differentiableAt
    have hi : DifferentiableAt ℂ (fun z : ℂ => a 1 / z) s := by fun_prop (disch := assumption)
    exact (hf'.sub_const _).sub hi
  have hbd (s : ℂ) (hs : s ∈ exterior γ η) : ‖q s‖ * ‖s‖ ^ 2 ≤ B * σ := by
    have he := hasym 1 s hs
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, div_one, pow_one] at he
    have eq : q s = R 1 s := by change f s - a 0 - a 1 / s = _; linear_combination he
    simpa only [eq, pow_one, Nat.factorial_one, Nat.cast_one, mul_one, norm_mul, norm_pow] using
      (hb 1 s hs).le
  refine ⟨hd, hbd, fun c hc => ?_⟩
  let D := closedBall (0 : ℂ) (max γ 1) ∩ {s : ℂ | c ≤ s.re}
  have hDc : IsCompact D := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_re)
  have hD : ContinuousOn (fun s : ℂ => q s * (((1 + s.im ^ 2 : ℝ) : ℂ))) D := by
    refine ContinuousOn.mul
      (fun s hs => (hd _ (Or.inl (hc.trans_le hs.2))).continuousAt.continuousWithinAt) ?_
    fun_prop
  obtain ⟨K, hK⟩ := hDc.exists_bound_of_continuousOn hD
  refine ⟨max 0 (max K (2 * (B * σ))), le_max_left _ _, fun s hs => ?_⟩
  by_cases h : ‖s‖ ≤ max γ 1
  · have he := hK s ⟨by simpa using h, hs⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at he
    exact he.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hn : max γ 1 < ‖s‖ := lt_of_not_ge h
    have harg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hc.trans_le hs))
    have he := hbd s ⟨(le_max_left _ _).trans_lt hn, by linarith⟩
    have hi := pow_le_pow_left₀ (abs_nonneg s.im) (Complex.abs_im_le_norm s) 2
    rw [sq_abs] at hi
    have h1 := (le_max_right γ 1).trans hn.le
    have hn2 : 1 ≤ ‖s‖^2 := by nlinarith
    exact (show ‖q s‖ * (1 + s.im^2) ≤ 2 * (B * σ) by
      nlinarith [mul_le_mul_of_nonneg_left (show 1 + s.im^2 ≤ 2 * ‖s‖^2 by linarith)
        (norm_nonneg (q s))]).trans
      ((le_max_right _ _).trans (le_max_right _ _))

private def rightDecay (q : ℂ → ℂ) := ∀ c : ℝ, 0 < c → ∃ K ≥ (0 : ℝ),
  ∀ s : ℂ, c ≤ s.re → ‖q s‖ * (1 + s.im ^ 2) ≤ K

private theorem rightDecay_line {q : ℂ → ℂ} {c : ℝ} (hc : 0 < c)
    (hd : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ q s) (h : rightDecay q) :
    Integrable (fun y : ℝ => q (vert c y)) := by
  obtain ⟨K, _, hK⟩ := h c hc
  have hcont : Continuous (fun y : ℝ => q (vert c y)) := continuous_iff_continuousAt.mpr fun y =>
    (hd _ (by simpa using hc)).continuousAt.comp (by unfold vert; fun_prop)
  refine (integrable_inv_one_add_sq.const_mul K).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  simpa using hK (vert c y) (by simp)

private theorem inverseLine_indep {q : ℂ → ℂ} (hd : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ q s)
    (h : rightDecay q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    inverseLine q b t = inverseLine q a t := by
  obtain ⟨K, hK0, hK⟩ := h (min a b) (lt_min ha hb)
  unfold inverseLine
  congr 1
  apply vert_shift (F := fun s => Complex.exp ((t : ℂ) * s) * q s)
    (a := a) (b := b) (C := Real.exp (|t| * (max a b)) * K)
  · intro z hz
    exact (Complex.differentiable_exp.differentiableAt.comp z (differentiableAt_id.const_mul _)).mul
      (hd z ((lt_min ha hb).trans_le hz.1))
  · intro s hs
    rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul, mul_assoc]
    apply mul_le_mul _ _ (norm_nonneg _) (Real.exp_pos _).le
    · apply Real.exp_le_exp.mpr
      exact mul_le_mul (le_abs_self _) hs.2 ((lt_min ha hb).le.trans hs.1) (abs_nonneg _)
    · rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact hK _ hs.1

private theorem inverseLine_estimate {q : ℂ → ℂ} {c K : ℝ}
    (h : ∀ s : ℂ, c ≤ s.re → ‖q s‖ * (1 + s.im ^ 2) ≤ K) (x t : ℝ) (hx : c ≤ x) :
    ‖inverseLine q x t‖ ≤
      ((1 / (2 * Real.pi)) * K * (∫ y : ℝ, (1 + y ^ 2)⁻¹)) * Real.exp (x * t) := by
  let N := 1 / (2 * Real.pi)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have he : ‖∫ y : ℝ, Complex.exp ((t : ℂ) * vert x y) * q (vert x y)‖ ≤
      ∫ y : ℝ, (Real.exp (x*t) * K) * (1 + y ^ 2)⁻¹ := by
    refine norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
      (ae_of_all _ fun y => ?_)
    simp only [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul, vert_re]
    rw [mul_comm t x, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    simpa using h (vert x y) (by simpa using hx)
  rw [integral_const_mul] at he
  rw [inverseLine, norm_smul, Real.norm_of_nonneg hN]
  exact (mul_le_mul_of_nonneg_left he hN).trans_eq (by dsimp [N]; ring)

private theorem inverseLine_neg {q : ℂ → ℂ} (hd : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ q s)
    (h : rightDecay q) {t : ℝ} (ht : t < 0) : inverseLine q 1 t = 0 := by
  obtain ⟨K, _, hK⟩ := h 1 one_pos
  have hh : ∀ᶠ x : ℝ in atTop, ‖inverseLine q 1 t‖ ≤
      ((1 / (2 * Real.pi)) * K * (∫ y : ℝ, (1 + y ^ 2)⁻¹)) * Real.exp (x*t) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [← inverseLine_indep hd h one_pos (one_pos.trans_le hx) t]
    exact inverseLine_estimate hK x t hx
  have hlim := Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg ht)
  apply norm_le_zero_iff.mp
  simpa using (le_of_tendsto_of_tendsto tendsto_const_nhds
    (hlim.const_mul ((1 / (2 * Real.pi)) * K * (∫ y : ℝ, (1 + y ^ 2)⁻¹))) hh)

/-! ### Fourier inversion on a vertical line -/

private noncomputable def freqSlice (q : ℂ → ℂ) (c : ℝ) (ξ : ℝ) := q (vert c (2 * Real.pi * ξ))

private theorem inverseLine_fourier (q : ℂ → ℂ) (c t : ℝ) :
    𝓕⁻ (freqSlice q c) t = Complex.exp (-(c : ℂ) * t) * inverseLine q c t := by
  let D (y : ℝ) := Complex.exp ((y : ℂ) * Complex.I * t) * q (vert c y)
  have hs := Measure.integral_comp_mul_left D (2 * Real.pi)
  have hp : 0 < 2 * Real.pi := by positivity
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  calc _ = ∫ ξ : ℝ, D (2 * Real.pi * ξ) := by
               apply integral_congr_ae; refine ae_of_all _ fun ξ => ?_
               simp only [D, freqSlice, smul_eq_mul]; congr 2; push_cast; ring
       _ = (1 / (2 * Real.pi) : ℝ) • ∫ y : ℝ, D y := by
             simpa [one_div, abs_of_pos (inv_pos.mpr hp)] using hs
       _ = _ := by
         have he : (∫ y : ℝ, D y) = Complex.exp (-(c : ℂ) * t) *
             ∫ y : ℝ, Complex.exp ((t : ℂ) * vert c y) * q (vert c y) := by
           rw [← integral_const_mul]
           apply integral_congr_ae; refine ae_of_all _ fun y => ?_
           dsimp only [D]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; unfold vert; ring
         rw [inverseLine, Complex.real_smul, Complex.real_smul, he]; ring

private theorem inverseLine_laplace {q : ℂ → ℂ} (hd : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ q s)
    (h : rightDecay q) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-z * t) * inverseLine q 1 t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) * inverseLine q 1 t) = q z := by
  let c := z.re
  have hc : 0 < c := hz
  let a := c/2
  have ha : 0 < a := half_pos hc
  have hac : a < c := half_lt_self hc
  let ξ := z.im / (2 * Real.pi)
  have hp : 0 < 2 * Real.pi := by positivity
  have hv : vert c (2 * Real.pi * ξ) = z := by
    apply Complex.ext <;> simp [c, ξ]
    field_simp
  let G := freqSlice q c
  have hi : Integrable G := (rightDecay_line hc hd h).comp_mul_left' hp.ne'
  have hcont : Continuous G := continuous_iff_continuousAt.mpr fun t =>
    (hd _ (by simpa using hc)).continuousAt.comp (by dsimp [vert]; fun_prop)
  have hJ (t : ℝ) : 𝓕⁻ G t = Complex.exp (-(c : ℂ) * t) * inverseLine q 1 t :=
    (inverseLine_fourier q c t).trans (by rw [inverseLine_indep hd h one_pos hc])
  have hzero {t : ℝ} (ht : t < 0) : 𝓕⁻ G t = 0 := by rw [hJ, inverseLine_neg hd h ht, mul_zero]
  have hfc : Continuous (𝓕 G) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  have hjc : Continuous (𝓕⁻ G) := by
    rw [show 𝓕⁻ G = fun t : ℝ => 𝓕 G (-t) from funext fun t => Real.fourierInv_eq_fourier_neg ..]
    exact hfc.comp continuous_neg
  obtain ⟨K, _, hK⟩ := h a ha
  let P := (1 / (2 * Real.pi)) * K * (∫ y : ℝ, (1 + y^2)⁻¹)
  have hb (t : ℝ) : ‖𝓕⁻ G t‖ ≤ P * Real.exp ((a-c)*t) := by
    rw [hJ, norm_mul, Complex.norm_exp, ← inverseLine_indep hd h one_pos ha]
    rw [show (-(c : ℂ) * t).re = -c*t by simp [Complex.mul_re]]
    calc _ ≤ Real.exp (-c*t) * (P * Real.exp (a*t)) :=
             mul_le_mul_of_nonneg_left (inverseLine_estimate hK a t le_rfl) (Real.exp_pos _).le
         _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hji : Integrable (𝓕⁻ G) := by
    rw [← integrableOn_univ, ← Iio_union_Ici (a := (0:ℝ))]
    apply IntegrableOn.union
    · exact (integrableOn_zero (μ := volume) (s := Iio (0:ℝ))).congr_fun
        (fun t ht => (hzero ht).symm) measurableSet_Iio
    · rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact ((integrableOn_exp_mul_Ioi (sub_neg.mpr hac) 0).const_mul P).mono'
        hjc.aestronglyMeasurable (ae_of_all _ hb)
  have hfi : Integrable (𝓕 G) := by
    simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using hji.comp_neg
  have hinv := congrFun (hcont.fourier_fourierInv_eq hi hfi) ξ
  let E (t : ℝ) := Complex.exp (-z * t) * inverseLine q 1 t
  have hk (t : ℝ) : Complex.exp (-(2 * Real.pi * (t : ℂ) * ξ * Complex.I)) * 𝓕⁻ G t = E t := by
    rw [hJ, ← mul_assoc, ← Complex.exp_add]
    dsimp only [E]
    congr 2
    rw [← hv]
    dsimp [vert]; push_cast; ring
  rw [Real.fourier_real_eq_integral_exp_smul] at hinv
  have heq : (∫ t : ℝ, E t) = q z := by
    convert hinv using 1
    · apply integral_congr_ae; apply ae_of_all; intro t
      simp only [smul_eq_mul]; rw [← hk]; congr 2; push_cast; ring
    · change q z = q (vert c (2*Real.pi*ξ)); rw [hv]
  have hEi : Integrable E := by
    apply hji.norm.mono' _ (ae_of_all _ fun t => ?_)
    · have he : E = fun t : ℝ => Complex.exp (-(2 * Real.pi * (t : ℂ) * ξ * Complex.I)) * 𝓕⁻ G t :=
        funext fun t => (hk t).symm
      rw [he]; exact (Continuous.mul (by fun_prop) hjc).aestronglyMeasurable
    · rw [← hk, norm_mul, Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
  refine ⟨hEi.integrableOn, ?_⟩
  change ∫ t in Ioi (0:ℝ), E t = q z
  rw [← heq, ← integral_Ici_eq_integral_Ioi]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
    change Complex.exp _ * inverseLine q 1 t = 0
    rw [inverseLine_neg hd h (lt_of_not_ge ht), mul_zero]

private theorem right_borel_laplace {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hd : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ (regularPart f a) s)
    (h : rightDecay (regularPart f a))
    {z : ℂ} (hz : 0 < z.re) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) * (a 1 + inverseLine (regularPart f a) 1 t))
        = f z - a 0 := by
  obtain ⟨hi, he⟩ := inverseLine_laplace hd h hz
  have hn : (-z).re < 0 := by simpa using hz
  have hz0 : z ≠ 0 := fun he => by simp [he] at hz
  simp_rw [mul_add]
  rw [integral_add ((integrableOn_exp_mul_complex_Ioi hn 0).mul_const _) hi, integral_mul_const,
    integral_exp_mul_complex_Ioi hn, he]
  simp [regularPart, div_eq_mul_inv, mul_comm]

/-! ### Vertical contours in the scaled variable -/

private noncomputable def chart (q : ℂ → ℂ) (L : ℝ) (t : ℂ) :=
  inverseLine (fun s => q (s / t)) L 1 / t

private def chartOK (q : ℂ → ℂ) (t : ℂ) (L K : ℝ) := ∀ s : ℂ, L ≤ s.re →
  DifferentiableAt ℂ q (s/t) ∧ ‖q (s/t)‖ * ‖s/t‖ ^ 2 ≤ K

private theorem arg_div_bound {s t : ℂ} {β : ℝ} (hs : 0 < s.re) (ht : t ≠ 0)
    (ha : |t.arg| < β) : |(s / t).arg| < Real.pi / 2 + β := by
  rcases le_or_gt β (Real.pi / 2) with hβ | hβ
  swap
  · exact (Complex.abs_arg_le_pi _).trans_lt (by linarith)
  have hs' := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs)
  have hs0 : s ≠ 0 := fun e => by simp [e] at hs
  have hπ := Real.pi_pos
  have hn : t.arg ≠ Real.pi := by intro h; rw [h, abs_of_pos hπ] at ha; linarith
  have hi : (t⁻¹).arg = -t.arg := by simp [Complex.arg_inv, hn]
  have h := (abs_add_le s.arg (-t.arg)).trans_lt (by rw [abs_neg]; linarith : _ < Real.pi / 2 + β)
  rw [div_eq_mul_inv, (Complex.arg_mul_eq_add_arg_iff hs0 (inv_ne_zero ht)).mpr, hi]
  · exact h
  · rw [hi]; have hh := abs_lt.mp h; constructor <;> linarith [hh.1, hh.2]

private theorem chartOK_exterior {q : ℂ → ℂ} {t : ℂ} {L K γ β η : ℝ} (ht : t ≠ 0)
    (hγ : 0 ≤ γ) (ha : |t.arg| < β) (hη : β ≤ η) (hL : γ * ‖t‖ < L)
    (hd : ∀ z ∈ exterior γ η, DifferentiableAt ℂ q z)
    (hK : ∀ z ∈ exterior γ η, ‖q z‖ * ‖z‖ ^ 2 ≤ K) : chartOK q t L K := by
  intro s hs
  have hl := hL.trans_le hs
  have hmem : s/t ∈ exterior γ η := by
    constructor
    · rw [norm_div, lt_div_iff₀ (norm_pos_iff.mpr ht)]
      exact hl.trans_le (Complex.re_le_norm s)
    · linarith [arg_div_bound ((mul_nonneg hγ (norm_nonneg t)).trans_lt hl) ht ha]
  exact ⟨hd _ hmem, hK _ hmem⟩

private theorem chart_majorant {q : ℂ → ℂ} {t s : ℂ} {K : ℝ} (ht : t ≠ 0)
    (h : ‖q (s / t)‖ * ‖s / t‖ ^ 2 ≤ K) (hs : 1 ≤ s.re) :
    ‖q (s / t)‖ ≤ (K * ‖t‖ ^ 2) * (1 + s.im ^ 2)⁻¹ := by
  have hn := norm_pos_iff.mpr ht
  have hsq : 1 + s.im^2 ≤ ‖s‖^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
  rw [norm_div, div_pow, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hn)] at h
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hsq (norm_nonneg _)).trans h

private theorem chart_indep {q : ℂ → ℂ} {t : ℂ} {a b K : ℝ} (ht : t ≠ 0)
    (h1 : 1 ≤ min a b) (h : chartOK q t (min a b) K) : chart q b t = chart q a t := by
  unfold chart inverseLine
  simp only [Complex.ofReal_one, one_mul]
  congr 2
  apply vert_shift (F := fun s => Complex.exp s * q (s/t)) (a := a) (b := b)
    (C := Real.exp (max a b) * (K * ‖t‖^2))
  · intro s hs
    exact Complex.differentiableAt_exp.mul ((h s hs.1).1.comp s (differentiableAt_id.div_const _))
  · intro s hs
    rw [norm_mul, Complex.norm_exp, mul_assoc]
    exact mul_le_mul (Real.exp_le_exp.mpr hs.2) (chart_majorant ht (h s hs.1).2 (h1.trans hs.1))
      (norm_nonneg _) (Real.exp_pos _).le

private noncomputable def sectorBorel (a : ℕ → ℂ) (q : ℂ → ℂ) (γ : ℝ) (t : ℂ) :=
  a 1 + chart q (1 + γ * ‖t‖) t

private theorem chart_real {q : ℂ → ℂ} {t : ℝ} (ht : 0 < t) (L : ℝ) :
    chart q L (t : ℂ) = inverseLine q (L / t) t := by
  let F (v : ℝ) := Complex.exp ((t : ℂ) * vert (L/t) v) * q (vert (L/t) v)
  have hv (y : ℝ) : vert L y / (t : ℂ) = vert (L/t) (y/t) := by
    dsimp [vert]; push_cast; ring
  have he (y : ℝ) : Complex.exp (vert L y) * q (vert L y / (t : ℂ)) = F (t⁻¹ * y) := by
    have he' := hv y
    dsimp only [F]; rw [mul_comm t⁻¹ y, ← div_eq_mul_inv, ← he']
    congr 2; field_simp [ht.ne']
  have hs := Measure.integral_comp_mul_left F t⁻¹
  simp only [inv_inv, abs_of_pos ht] at hs
  unfold chart inverseLine
  simp only [Complex.ofReal_one, one_mul, he, hs, Complex.real_smul, ← mul_assoc]
  change _ = _ * ∫ y, F y
  field_simp [ht.ne']

/-! ### Holomorphic dependence on the sector parameter -/

private theorem sectorBorel_diff {q : ℂ → ℂ} (a : ℕ → ℂ) {γ η β K : ℝ} (hγ : 0 ≤ γ)
    (hη : β ≤ η)
    (hd : ∀ z ∈ exterior γ η, DifferentiableAt ℂ q z)
    (hK : ∀ z ∈ exterior γ η, ‖q z‖ * ‖z‖ ^ 2 ≤ K)
    {t : ℂ} (ht : t ≠ 0) (ha : |t.arg| < β) : DifferentiableAt ℂ (sectorBorel a q γ) t := by
  have hK0 : 0 ≤ K := by
    have hz : ((γ + 1 : ℝ) : ℂ) ∈ exterior γ η := by
      refine ⟨?_, ?_⟩
      · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
      · rw [Complex.arg_ofReal_of_nonneg (by linarith), abs_zero]
        linarith [abs_nonneg t.arg, Real.pi_pos]
    exact (by positivity : (0 : ℝ) ≤ ‖q ((γ + 1 : ℝ) : ℂ)‖ * ‖((γ + 1 : ℝ) : ℂ)‖ ^ 2).trans
      (hK _ hz)
  have harg : ∀ᶠ v : ℂ in 𝓝 t, |v.arg| < β := by
    rcases le_or_gt β Real.pi with hβ | hβ
    · have hslit : t ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff_arg]
        refine ⟨fun h => ?_, ht⟩
        have h2 := ha
        rw [h, abs_of_pos Real.pi_pos] at h2
        linarith
      exact (Complex.continuousAt_arg hslit).abs.eventually_lt_const ha
    · exact Filter.Eventually.of_forall fun v => (Complex.abs_arg_le_pi v).trans_lt hβ
  let N := ‖t‖ + 1
  let L := 2 + γ * N
  have hN : ‖t‖ < N := by dsimp [N]; linarith
  have hL : 1 ≤ L := by dsimp [L]; linarith [mul_nonneg hγ ((norm_nonneg t).trans hN.le)]
  have hU : ∀ᶠ v : ℂ in 𝓝 t, v ≠ 0 ∧ |v.arg| < β ∧ ‖v‖ < N :=
    (eventually_ne_nhds ht).and (harg.and
      (continuous_norm.continuousAt.eventually_lt_const hN))
  obtain ⟨r, hr0, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hab (v : ℂ) (hv : v ∈ ball t r) : chartOK q v (1 + γ*‖v‖) K :=
    chartOK_exterior (hball hv).1 hγ (hball hv).2.1 hη (by linarith) hd hK
  have hle (v : ℂ) (hv : v ∈ ball t r) : 1 + γ*‖v‖ ≤ L := by
    dsimp [L]; linarith [mul_le_mul_of_nonneg_left (hball hv).2.2.le hγ]
  have hOK (v : ℂ) (hv : v ∈ ball t r) (y : ℝ) := hab v hv (vert L y) (by simpa using hle v hv)
  have heq : sectorBorel a q γ =ᶠ[𝓝 t] fun v => a 1 + chart q L v := by
    filter_upwards [ball_mem_nhds t hr0] with v hv
    unfold sectorBorel
    congr 1; symm
    apply chart_indep (hball hv).1
    · rw [min_eq_left (hle v hv)]; linarith [mul_nonneg hγ (norm_nonneg v)]
    · simpa only [min_eq_left (hle v hv)] using hab v hv
  let F (v : ℂ) (y : ℝ) := Complex.exp (vert L y) * q (vert L y / v)
  let F' (v : ℂ) (y : ℝ) := Complex.exp (vert L y) *
    (deriv q (vert L y / v) * (-(vert L y) / v ^ 2))
  have hdF (v : ℂ) (hv : v ∈ ball t r) (y : ℝ) : HasDerivAt (fun w => F w y) (F' v y) v := by
    have hg := (hasDerivAt_const v (vert L y)).div (hasDerivAt_id v) (hball hv).1
    have hg' : HasDerivAt (fun w : ℂ => vert L y / w) (-vert L y / v^2) v := by
      simpa [Pi.div_def, id_def] using hg
    exact (((hOK v hv y).1.hasDerivAt.comp v hg').const_mul _)
  have hm (v : ℂ) (hv : v ∈ ball t r) : Continuous (F v) := by
    apply continuous_iff_continuousAt.mpr; intro y
    exact (by unfold vert; fun_prop : ContinuousAt (fun u => Complex.exp (vert L u)) y).mul
      ((hOK v hv y).1.continuousAt.comp (f := fun b : ℝ => vert L b / v)
        (show ContinuousAt (fun b : ℝ => vert L b / v) y by
          unfold vert; fun_prop))
  let W (y : ℝ) := (Real.exp L * (K * N ^ 2)) * (1+y^2)⁻¹
  have hWi : Integrable W := integrable_inv_one_add_sq.const_mul _
  have hW (v : ℂ) (hv : v ∈ ball t r) (y : ℝ) : ‖F v y‖ ≤ W y := by
    simp only [F, W, norm_mul, Complex.norm_exp, vert_re, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have h := chart_majorant (hball hv).1 (hOK v hv y).2 (by simpa using hL)
    simp only [vert_im, mul_assoc] at h
    exact h.trans (by gcongr; exact (hball hv).2.2.le)
  have hbt : t ∈ ball t r := mem_ball_self hr0
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure ℝ))
    (F := F) (F' := F') (bound := fun y => W y / (r/2)) (ball_mem_nhds t (half_pos hr0))
    (Filter.eventually_of_mem (ball_mem_nhds t hr0) fun v hv => (hm v hv).aestronglyMeasurable)
    (hWi.mono' (hm t hbt).aestronglyMeasurable (ae_of_all _ (hW t hbt)))
    (show AEStronglyMeasurable (F' t) volume by
      dsimp [F', vert]
      exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
        ((((measurable_deriv q).comp (by fun_prop)).aestronglyMeasurable).mul (by fun_prop)))
    (ae_of_all _ fun y v hv => by
      have hsub : closedBall v (r/2) ⊆ ball t r := fun w hw =>
        (dist_triangle w v t).trans_lt (by linarith [mem_closedBall.mp hw, mem_ball.mp hv])
      have hvr := hsub (mem_closedBall_self (half_pos hr0).le)
      rw [← (hdF v hvr y).deriv]
      apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr0)
      · apply DifferentiableOn.diffContOnCl
        rw [closure_ball _ (half_pos hr0).ne']
        exact fun w hw => (hdF w (hsub hw) y).differentiableAt.differentiableWithinAt
      · exact fun w hw => hW w (hsub (sphere_subset_closedBall hw)) y)
    (hWi.div_const _)
    (ae_of_all _ fun y v hv => hdF v (ball_subset_ball (half_le_self hr0.le) hv) y)
  apply DifferentiableAt.congr_of_eventuallyEq _ heq
  unfold chart inverseLine
  simp only [Complex.ofReal_one, one_mul, Complex.real_smul]
  exact ((hh.2.differentiableAt.const_mul _).div differentiableAt_id ht).const_add _

/-! ### Identification with the coefficient germ by its moments -/

private noncomputable def truncQ (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :=
  ∑ k ∈ Finset.range n, a (k+2) / z^(k+2)

private theorem truncQ_eq (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    ∑ k ∈ Finset.range (n + 1 + 1), a k / z ^ k = a 0 + a 1 / z + truncQ a n z := by
  induction n with
  | zero => simp [truncQ, Finset.sum_range_succ]
  | succ n h =>
    rw [Finset.sum_range_succ, h, add_assoc]
    simp only [truncQ, Finset.sum_range_succ]

private theorem truncQ_int (a : ℕ → ℂ) (n : ℕ) {L : ℝ} (hL : 0 < L) (t : ℂ) :
    Integrable fun y : ℝ => Complex.exp (vert L y) * truncQ a n (vert L y / t) := by
  simp only [truncQ, Finset.mul_sum]
  apply MeasureTheory.integrable_finsetSum; intro k _
  have h := integrable_cpow_mul_inv_sub_pow (m := k+2) (a := 0) (by omega) hL (Real.exp_pos (-1))
  simp only [Complex.ofReal_zero, sub_zero, MellinInversePowerOfLinear.ofReal_exp_cpow] at h
  refine (h.const_mul (a (k+2) * t^(k+2))).congr (ae_of_all _ fun y => ?_)
  dsimp only
  rw [div_pow, div_div_eq_mul_div]
  simp only [vert, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
    neg_neg, div_eq_mul_inv]; ring

private theorem chart_truncQ (a : ℕ → ℂ) (n : ℕ) {L : ℝ} (hL : 0 < L) {t : ℂ} (ht : t ≠ 0) :
    a 1 + chart (truncQ a n) L t = ∑ k ∈ Finset.range (n + 1), a (k + 1) / k.factorial * t ^ k := by
  induction n with
  | zero => simp [truncQ, chart, inverseLine]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, add_assoc]
    congr 1
    let T (y : ℝ) := Complex.exp (vert L y) * (vert L y ^ (n+2))⁻¹
    let c := a (n+2) * t^(n+2)
    have h1 (y : ℝ) : Complex.exp (vert L y) * truncQ a (n+1) (vert L y / t) =
        Complex.exp (vert L y) * truncQ a n (vert L y / t) + c * T y := by
      simp only [truncQ, Finset.sum_range_succ, mul_add, add_right_inj, T, c]
      rw [div_pow, div_div_eq_mul_div]; ring
    have hi := integrable_cpow_mul_inv_sub_pow (m := n+2) (a := 0) (by omega) hL (Real.exp_pos (-1))
    have hT : Integrable T := by simpa only [T, vert, Complex.ofReal_zero, sub_zero,
      MellinInversePowerOfLinear.ofReal_exp_cpow, Complex.ofReal_neg, Complex.ofReal_one,
      neg_one_mul, neg_neg] using hi
    have hm := inverseLine_moment (n := n+1) (by omega) hL
    simp only [inverseLine, Complex.ofReal_one, one_mul, Complex.real_smul] at hm
    unfold chart inverseLine
    simp only [Complex.ofReal_one, one_mul, h1, integral_add (truncQ_int a n hL t) (hT.const_mul c),
      integral_const_mul, Complex.real_smul, mul_add, add_div, add_right_inj]
    change _ * (c * ∫ y : ℝ, T y) / t = _
    rw [mul_left_comm, show ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ y : ℝ, T y) = _ from hm]
    dsimp only [c]; rw [show n+2 = (n+1)+1 from rfl, pow_succ]; field_simp

private theorem chartQ_error {q : ℂ → ℂ} {a : ℕ → ℂ} {γ η β B σ : ℝ}
    (hγ : 0 ≤ γ) (hη : β ≤ η) (hB : 0 < B) (hσ : 0 < σ)
    (hd : ∀ z ∈ exterior γ η, DifferentiableAt ℂ q z)
    (hK : ∀ z ∈ exterior γ η, ‖q z‖ * ‖z‖ ^ 2 ≤ B * σ)
    (he : ∀ n z, z ∈ exterior γ η → ‖q z - truncQ a n z‖ * ‖z‖ ^ (n + 2) ≤
        B * σ ^ (n + 1) * (n + 1).factorial)
    {t : ℂ} (ht : t ≠ 0) (ha : |t.arg| < β) (n : ℕ) (hn : γ * ‖t‖ < (n + 1 : ℕ)) :
    let rate := Real.exp 1 * σ * ‖t‖
    let C := (1 / (2*Real.pi)) * B * σ * ‖t‖ * Real.exp 1 * (∫ y : ℝ, (1+y^2)⁻¹)
    ‖sectorBorel a q γ t - ∑ k ∈ Finset.range (n+1), a (k+1) / k.factorial * t^k‖ ≤
      C * ((n : ℝ)+1) * rate^n := by
  intro rate C
  let L := ((n+1 : ℕ) : ℝ)
  have hL : 0 < L := by dsimp [L]; positivity
  have h1 : 1 ≤ L := by dsimp [L]; exact_mod_cast (show 1 ≤ n+1 by omega)
  have hind : chart q (1 + γ*‖t‖) t = chart q L t := by
    apply chart_indep ht (le_min h1 (by linarith [mul_nonneg hγ (norm_nonneg t)]))
    exact chartOK_exterior ht hγ ha hη (lt_min hn (by linarith)) hd hK
  rw [sectorBorel, hind, ← chart_truncQ a n hL ht, add_sub_add_left_eq_sub]
  let z (y : ℝ) := vert L y / t
  have hmem (y : ℝ) : z y ∈ exterior γ η := by
    refine ⟨?_, ?_⟩
    · rw [show ‖z y‖ = ‖vert L y‖ / ‖t‖ from norm_div .., lt_div_iff₀ (norm_pos_iff.mpr ht)]
      exact (show γ*‖t‖ < L from hn).trans_le
        (show L ≤ ‖vert L y‖ by simpa using Complex.re_le_norm (vert L y))
    · linarith [arg_div_bound (s := vert L y) (by simpa using hL) ht ha]
  have hiq : Integrable fun y : ℝ => Complex.exp (vert L y) * q (z y) := by
    have hc : Continuous (fun y : ℝ => q (z y)) := continuous_iff_continuousAt.mpr fun y =>
      (hd _ (hmem y)).continuousAt.comp (by dsimp [z,vert]; fun_prop)
    apply (integrable_inv_one_add_sq.const_mul (Real.exp L * (B*σ*‖t‖^2))).mono'
      ((Continuous.mul (by unfold vert; fun_prop) hc).aestronglyMeasurable)
    refine ae_of_all _ fun y => ?_
    change ‖Complex.exp (vert L y) * q (z y)‖ ≤ _
    rw [norm_mul, Complex.norm_exp, vert_re, mul_assoc (Real.exp L)]
    exact mul_le_mul_of_nonneg_left
      (by simpa using chart_majorant ht (hK _ (hmem y)) (by simpa using h1)) (Real.exp_pos _).le
  let D := B * σ * ‖t‖^2 * L * (σ*‖t‖)^n
  have hrem (y : ℝ) : ‖q (z y) - truncQ a n (z y)‖ ≤ D * (1+y^2)⁻¹ := by
    have h := he n _ (hmem y)
    have hnt := norm_pos_iff.mpr ht
    rw [show ‖z y‖ = ‖vert L y‖ / ‖t‖ from norm_div .., div_pow,
      ← mul_div_assoc, div_le_iff₀ (by positivity)] at h
    have hl : L ≤ ‖vert L y‖ := by simpa using Complex.re_le_norm (vert L y)
    have hy : 1+y^2 ≤ ‖vert L y‖^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, vert_re, vert_im]
      nlinarith
    have hf : (((n+1).factorial : ℕ) : ℝ) ≤ L^(n+1) := by
      unfold L
      exact_mod_cast Nat.factorial_le_pow (n+1)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    apply (mul_le_mul_iff_right₀ (pow_pos hL n)).mp
    calc _ = ‖q (z y) - truncQ a n (z y)‖ * (L^n * (1+y^2)) := by ring
         _ ≤ ‖q (z y) - truncQ a n (z y)‖ * (‖vert L y‖^n * ‖vert L y‖^2) :=
             mul_le_mul_of_nonneg_left
               (mul_le_mul (pow_le_pow_left₀ hL.le hl n) hy (by positivity) (by positivity))
               (norm_nonneg _)
         _ ≤ B * σ^(n+1) * (n+1).factorial * ‖t‖^(n+2) := by simpa only [← pow_add] using h
         _ ≤ B * σ^(n+1) * L^(n+1) * ‖t‖^(n+2) := by gcongr
         _ = _ := by dsimp [D]; rw [mul_pow, pow_add ‖t‖, pow_succ σ, pow_succ L]; ring
  have hi := norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul (Real.exp L * D))
    (ae_of_all volume fun y : ℝ =>
      show ‖Complex.exp (vert L y) * q (z y) -
          Complex.exp (vert L y) * truncQ a n (z y)‖ ≤ _ by
        rw [← mul_sub, norm_mul, Complex.norm_exp, vert_re, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hrem y) (Real.exp_pos _).le)
  unfold chart inverseLine
  simp only [Complex.ofReal_one, one_mul, ← sub_div, ← smul_sub, norm_div, norm_smul]
  have ht0 := norm_pos_iff.mpr ht
  rw [Real.norm_of_nonneg (by positivity)]
  have heL : Real.exp L = Real.exp 1 ^ n * Real.exp 1 := by
    dsimp [L]; push_cast; rw [Real.exp_add]; congr 1; simp
  rw [integral_sub hiq (truncQ_int a n hL t), integral_const_mul] at hi
  calc _ ≤ (1 / (2 * Real.pi)) * ((Real.exp L * D) * (∫ y : ℝ, (1+y^2)⁻¹)) / ‖t‖ := by
         gcongr
         exact (Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)).ge
       _ = _ := by rw [heL]; dsimp [D, C, L, rate]; push_cast; simp only [mul_pow]; field_simp

/-! ### Analytic continuation along radial segments -/

private def borelSector (β : ℝ) := {t : ℂ | t ≠ 0 ∧ |t.arg| < β}

private theorem borelSector_open {β : ℝ} : IsOpen (borelSector β) := by
  apply isOpen_iff_mem_nhds.mpr; intro t ht
  rcases le_or_gt β Real.pi with hβ | hβ
  · have hslit : t ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff_arg]
      refine ⟨fun h => ?_, ht.1⟩
      have h2 := ht.2
      rw [h, abs_of_pos Real.pi_pos] at h2
      linarith
    exact (eventually_ne_nhds ht.1).and
      ((Complex.continuousAt_arg hslit).abs.eventually_lt_const ht.2)
  · exact (eventually_ne_nhds ht.1).mono fun v hv => ⟨hv, (Complex.abs_arg_le_pi v).trans_lt hβ⟩

private theorem radial_agreement {g h : ℂ → ℂ} {r b β : ℝ} (hb : 0 < b)
    (hg : AnalyticOnNhd ℂ g (ball 0 r)) (hh : AnalyticOnNhd ℂ h (borelSector β))
    (he : ∀ t ∈ borelSector β, ‖t‖ < r → ‖t‖ < b → g t = h t) :
    ∀ t ∈ borelSector β, ‖t‖ < r → g t = h t := by
  intro t ht htr
  let ray (s : ℝ) := (s : ℂ) * t
  let S := ray '' Ioc 0 1
  have hnt := norm_pos_iff.mpr ht.1
  have hc : Continuous ray := by unfold ray; fun_prop
  have hm (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) : ray s ∈ ball 0 r ∩ borelSector β := by
    refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.1.ne') ht.1, ?_⟩
    · unfold ray; rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
      exact (mul_le_of_le_one_left hnt.le hs.2).trans_lt htr
    · simpa only [ray, Complex.arg_real_mul _ hs.1] using ht.2
  have hsub : S ⊆ ball 0 r ∩ borelSector β := by rintro _ ⟨s, hs, rfl⟩; exact hm s hs
  let s := min 1 (b / (2*‖t‖))
  have hs : s ∈ Ioc (0:ℝ) 1 := ⟨lt_min one_pos (div_pos hb (by positivity)), min_le_left ..⟩
  have hsmall : ‖ray s‖ < b := by
    unfold ray; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
    calc s * ‖t‖ ≤ (b / (2*‖t‖)) * ‖t‖ := by gcongr; exact min_le_right ..
         _ = b/2 := by field_simp
         _ < _ := half_lt_self hb
  have hmem := hm s hs
  have hev : g =ᶠ[𝓝 (ray s)] h := by
    filter_upwards [((isOpen_ball.inter borelSector_open).mem_nhds hmem),
      continuous_norm.continuousAt.eventually_lt_const hsmall] with v hv hv'
    exact he v hv.2 (mem_ball_zero_iff.mp hv.1) hv'
  have hEq := (hg.mono (hsub.trans inter_subset_left)).eqOn_of_preconnected_of_eventuallyEq
    (hh.mono (hsub.trans inter_subset_right)) (isPreconnected_Ioc.image ray hc.continuousOn)
    (mem_image_of_mem ray hs) hev
  exact hEq (show t ∈ S from ⟨1, ⟨one_pos, le_rfl⟩, by simp [ray]⟩)

private theorem chart_match {a : ℕ → ℂ} {q : ℂ → ℂ} {γ η β B σ A ρ : ℝ}
    (hγ : 0 ≤ γ) (hη : β ≤ η) (hB : 0 < B) (hσ : 0 < σ)
    (ha : ∀ n : ℕ, ‖a n‖ < A * ρ ^ n * n.factorial)
    (hd : ∀ z ∈ exterior γ η, DifferentiableAt ℂ q z)
    (hK : ∀ z ∈ exterior γ η, ‖q z‖ * ‖z‖ ^ 2 ≤ B * σ)
    (he : ∀ n z, z ∈ exterior γ η → ‖q z - truncQ a n z‖ * ‖z‖ ^ (n + 2) ≤
        B * σ ^ (n + 1) * (n + 1).factorial) :
    ∀ t ∈ borelSector β, ‖t‖ < 1 / ρ → borelGerm a t = sectorBorel a q γ t := by
  apply radial_agreement (b := 1/(Real.exp 1 * σ)) (by positivity)
    (fun z hz => (borelGerm_spec a ha (mem_ball_zero_iff.mp hz)).2)
  · exact (show DifferentiableOn ℂ _ (borelSector β) from fun z hz =>
      (sectorBorel_diff a hγ hη hd hK
        hz.1 hz.2).differentiableWithinAt).analyticOnNhd
        borelSector_open
  intro t ht htr htb
  let v := Real.exp 1 * σ * ‖t‖
  have hv : ‖v‖ < 1 := by
    rw [Real.norm_of_nonneg (by dsimp [v]; positivity)]
    simpa only [v, mul_comm ‖t‖]
      using (lt_div_iff₀ (mul_pos (Real.exp_pos _) hσ)).mp htb
  let C := (1 / (2*Real.pi)) * B * σ * ‖t‖ * Real.exp 1 * (∫ y : ℝ, (1+y^2)⁻¹)
  have hs : Summable fun n : ℕ => C * ((n : ℝ)+1) * v^n :=
    (((summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hv).add
      (summable_geometric_of_norm_lt_one hv)).mul_left C).congr fun n => by ring
  have hlarge : ∀ᶠ n : ℕ in atTop, γ * ‖t‖ < ((n+1 : ℕ) : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (γ*‖t‖)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN.trans_le (by exact_mod_cast (show N ≤ n+1 by omega))
  have hlim := squeeze_zero_norm'
    (hlarge.mono fun n hn => chartQ_error hγ hη hB hσ hd hK he ht.1 ht.2 n hn)
    hs.tendsto_atTop_zero
  have hl := (borelGerm_spec a ha htr).1.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hzero := tendsto_nhds_unique (tendsto_const_nhds.sub hl) hlim
  exact (sub_eq_zero.mp hzero).symm

/-! ### Uniform growth on horizontal strips -/

private theorem chart_bound {q : ℂ → ℂ} {t : ℂ} {L K : ℝ} (ht : t ≠ 0) (hL : 1 ≤ L)
    (h : chartOK q t L K) : ‖chart q L t‖ ≤
      ((1 / (2 * Real.pi)) * K * (∫ y : ℝ, (1 + y ^ 2)⁻¹)) * ‖t‖ * Real.exp L := by
  have hest := inverseLine_estimate (q := fun s => q (s/t)) (c := L) (K := K*‖t‖^2)
    (fun s hs => (le_div_iff₀ (by positivity)).mp (by
      simpa only [div_eq_mul_inv] using chart_majorant ht (h s hs).2 (hL.trans hs))) L 1 le_rfl
  rw [mul_one] at hest
  rw [chart, norm_div, div_le_iff₀ (norm_pos_iff.mpr ht)]
  exact hest.trans_eq (by ring)

private theorem sectorBorel_strip {q : ℂ → ℂ} (a : ℕ → ℂ) {γ η β K : ℝ} (hγ : 0 ≤ γ)
    (hβ : β ≤ Real.pi / 2) (hη : β ≤ η)
    (hd : ∀ s : ℂ, 0 < s.re ∨ s ∈ exterior γ η → DifferentiableAt ℂ q s)
    (hK : ∀ z ∈ exterior γ η, ‖q z‖ * ‖z‖ ^ 2 ≤ K) (hq : rightDecay q)
    {ε H : ℝ} (hε : 0 < ε) (hH : 0 ≤ H) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ borelSector β, |t.im| ≤ H →
      ‖sectorBorel a q γ t‖ ≤ C * Real.exp (ε * t.re) := by
  let c := ε/2
  have hc : 0 < c := half_pos hε
  obtain ⟨J, hJ, hj⟩ := hq c hc
  let K' := max K (J*γ^2)
  have hK' : 0 ≤ K' := (mul_nonneg hJ (sq_nonneg γ)).trans (le_max_right ..)
  let D := (1 / (2 * Real.pi)) * K' * (∫ y : ℝ, (1+y^2)⁻¹)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let P := D * (c⁻¹ + H) * Real.exp (1+γ*H)
  refine ⟨‖a 1‖ + P, by dsimp [P]; positivity, fun t ht htH => ?_⟩
  have htr := (Complex.abs_arg_lt_pi_div_two_iff.mp (ht.2.trans_le hβ)).resolve_right ht.1
  let L := 1+c*t.re+γ*H
  let L₀ := 1+γ*‖t‖
  have hLo : 1 ≤ L₀ := by dsimp [L₀]; linarith [mul_nonneg hγ (norm_nonneg t)]
  have hL : 1 ≤ L := by dsimp [L]; linarith [mul_nonneg hc.le htr.le, mul_nonneg hγ hH]
  have hwide : chartOK q t L K' := by
    intro s hs
    let z := s/t
    by_cases hn : γ < ‖z‖
    · have hm : z ∈ exterior γ η :=
        ⟨hn, (arg_div_bound ((zero_lt_one.trans_le hL).trans_le hs) ht.1 ht.2).le.trans
          (by linarith)⟩
      exact ⟨hd z (Or.inr hm), (hK z hm).trans (le_max_left ..)⟩
    · have hn' := not_lt.mp hn
      have he : (z*t).re = s.re := by rw [div_mul_cancel₀ _ ht.1]
      rw [Complex.mul_re] at he
      have him : -(z.im * t.im) ≤ γ*H := (neg_le_abs _).trans (by
        rw [abs_mul]; exact mul_le_mul ((Complex.abs_im_le_norm z).trans hn') htH (abs_nonneg _) hγ)
      have hzr : c ≤ z.re := by
        apply (mul_le_mul_iff_left₀ htr).mp
        dsimp [L] at hs; nlinarith
      have hj' := hj z hzr
      have hz : ‖q z‖ ≤ J := by nlinarith [mul_nonneg (norm_nonneg (q z)) (sq_nonneg z.im)]
      exact ⟨hd z (Or.inl (hc.trans_le hzr)),
        (mul_le_mul hz (pow_le_pow_left₀ (norm_nonneg _) hn' 2) (sq_nonneg _) hJ).trans
          (le_max_right ..)⟩
  have hs : sectorBorel a q γ t = a 1 + chart q L t := by
    unfold sectorBorel; congr 1
    apply chart_indep (K := K') ht.1 (le_min hL hLo)
    rcases le_total L L₀ with hl | hl
    · simpa [min_eq_left hl] using hwide
    · rw [min_eq_right hl]
      have ho := chartOK_exterior ht.1 hγ ht.2 hη (show γ*‖t‖ < L₀ by dsimp [L₀]; linarith)
        (fun s hs => hd s (Or.inr hs)) hK
      exact fun s hs => ⟨(ho s hs).1, (ho s hs).2.trans (le_max_left ..)⟩
  have hnt : ‖t‖ ≤ (c⁻¹ + H) * Real.exp (c*t.re) := by
    have h1 : 1 ≤ Real.exp (c*t.re) := Real.one_le_exp (mul_nonneg hc.le htr.le)
    have hr : t.re ≤ c⁻¹ * Real.exp (c*t.re) := by
      rw [inv_mul_eq_div, le_div_iff₀ hc]; linarith [Real.add_one_le_exp (c*t.re), mul_comm c t.re]
    have hi := mul_le_mul_of_nonneg_left h1 hH
    rw [add_mul]; linarith [Complex.norm_le_abs_re_add_abs_im t, abs_of_pos htr]
  have Hbound := chart_bound ht.1 hL hwide
  have hcb : ‖chart q L t‖ ≤ P * Real.exp (ε*t.re) := by
    calc _ ≤ D * ‖t‖ * Real.exp L := Hbound
         _ ≤ D * ((c⁻¹+H)*Real.exp (c*t.re)) * Real.exp L := by gcongr
         _ = _ := by
           dsimp only [P]; rw [show L = (1+γ*H) + c*t.re by dsimp [L]; ring, Real.exp_add,
             show ε*t.re = c*t.re + c*t.re by dsimp [c]; ring, Real.exp_add (c*t.re) (c*t.re)]; ring
  rw [hs, add_mul]
  apply (norm_add_le ..).trans (add_le_add _ hcb)
  exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mul_nonneg hε.le htr.le))

private theorem strict_disk_cover {α ρ M₀ M p : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (hα' : α < Real.pi / 2) (hp : 1 < |p|) (hM : 0 < M) (hle : M ≤ M₀)
    (he : Real.exp (-(2 * Real.cos α) / (ρ * M₀)) -
      2 * Real.cos (Real.sin α / (ρ * M₀)) * Real.exp (-Real.cos α / (ρ * M₀)) + 1 - p ^ 2 = 0) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / ρ ∧ ∀ u : ℂ, ‖u‖ < 1 →
      ‖rescale M u‖ ≤ r ∨ rescale M u ∈ borelSector α := by
  have hM₀ : 0 < M₀ := hM.trans_le hle
  have hp2 : 1 < p ^ 2 := by nlinarith [sq_abs p, abs_nonneg p]
  let R := 1/(ρ*M₀)
  have hR : 0 < R := by dsimp [R]; positivity
  let E := Real.exp (-(R*Real.cos α))
  have hc : 2 * Real.cos (R * Real.sin α) < E := by
    have he₂ : Real.exp (-(2 * Real.cos α) / (ρ*M₀)) = E^2 := by
      dsimp [E,R]; rw [sq, ← Real.exp_add]; congr 1; ring
    have he₁ : Real.exp (-Real.cos α / (ρ*M₀)) = E := by dsimp [E,R]; congr 1; ring
    have he₃ : Real.sin α / (ρ*M₀) = R*Real.sin α := by dsimp [R]; ring
    rw [he₂, he₁, he₃] at he
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ E from (Real.exp_pos _).le),
      sub_pos.mpr hp2]
  have hv : ∀ᶠ x : ℝ in 𝓝 R, 2*Real.cos (x*Real.sin α) < Real.exp (-(x*Real.cos α)) :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) hc
  obtain ⟨r, hr, hr0, hrc⟩ := ((show ∀ᶠ x in 𝓝[<] R, x < R from self_mem_nhdsWithin).and
    (((eventually_gt_nhds hR).and hv).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨M*r, mul_pos hM hr0, ?_, fun u hu => ?_⟩
  · calc M*r < M*R := mul_lt_mul_of_pos_left hr hM
         _ ≤ M₀*R := mul_le_mul_of_nonneg_right hle hR.le
         _ = _ := by dsimp [R]; field_simp
  · have ht : rescale M u = (M : ℂ)*(-Complex.log (1-u)) := by unfold rescale; ring
    by_cases hz : rescale M u = 0
    · left; rw [hz, norm_zero]; positivity
    rcases normalized_log_domain hr0.le hα.le hα' hrc hu with h | h
    · left; rw [ht, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM.le]
      exact mul_le_mul_of_nonneg_left h.le hM.le
    · right; exact ⟨hz, by rwa [ht, Complex.arg_real_mul _ hM]⟩

private theorem watson_inverse_factorial_series_of_root
    (f : ℂ → ℂ) (a : ℕ → ℂ) (R : ℕ → ℂ → ℂ)
    (A B ρ σ γ α δ p M₀ : ℝ)
    (hγ : 0 ≤ γ) (hα : 0 < α) (hδ : 0 ≤ δ)
    (hangle : α + 3 * δ < Real.pi / 2)
    (hp_lower : 1 < |p|)
    (hanalytic_right : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re})
    (hanalytic_sector : AnalyticOnNhd ℂ f
      {z : ℂ | γ < ‖z‖ ∧ |Complex.arg z| ≤ Real.pi / 2 + α + 3 * δ})
    (hasymptotic : ∀ n : ℕ, ∀ z : ℂ,
      z ∈ {u : ℂ | γ < ‖u‖ ∧ |Complex.arg u| ≤ Real.pi / 2 + α + 3 * δ} →
      f z = ∑ k ∈ Finset.range (n + 1), a k / z ^ k + R n z)
    (ha_bound : ∀ n : ℕ, ‖a n‖ < A * ρ ^ n * n.factorial)
    (hR_bound : ∀ n : ℕ, ∀ z : ℂ,
      z ∈ {u : ℂ | γ < ‖u‖ ∧ |Complex.arg u| ≤ Real.pi / 2 + α + 3 * δ} →
      ‖R n z * z ^ (n + 1)‖ < B * σ ^ n * n.factorial)
    (hroot : Real.exp (-(2 * Real.cos α) / (ρ * M₀)) -
      2 * Real.cos (Real.sin α / (ρ * M₀)) * Real.exp (-Real.cos α / (ρ * M₀)) + 1 - p ^ 2 = 0) :
    ∀ M : ℝ, 0 < M → M ≤ M₀ → ∀ w : ℂ, 0 ≤ w.re →
      ∃ b : ℕ → ℂ, ∀ z : ℂ, 0 < z.re →
        Summable (fun k : ℕ =>
          ‖b (k + 1) /
            ∏ j ∈ Finset.range (k + 1),
              ((M : ℂ) * z + w + ((j + 1 : ℕ) : ℂ))‖) ∧
        HasSum
          (fun k : ℕ =>
            b (k + 1) /
              ∏ j ∈ Finset.range (k + 1),
                ((M : ℂ) * z + w + ((j + 1 : ℕ) : ℂ)))
          (f z - b 0) := by
  have hA : 0 < A := by simpa using (norm_nonneg _).trans_lt (ha_bound 0)
  have hρ : 0 < ρ := by
    have h := (norm_nonneg _).trans_lt (ha_bound 1)
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at h
    exact pos_of_mul_pos_right h hA.le
  have hz₀ : ((γ + 1 : ℝ) : ℂ) ∈
      {u : ℂ | γ < ‖u‖ ∧ |Complex.arg u| ≤ Real.pi / 2 + α + 3 * δ} := by
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    · rw [Complex.arg_ofReal_of_nonneg (by linarith), abs_zero]; positivity
  have hB : 0 < B := by simpa using (norm_nonneg _).trans_lt (hR_bound 0 _ hz₀)
  have hσ : 0 < σ := by
    have h := (norm_nonneg _).trans_lt (hR_bound 1 _ hz₀)
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at h
    exact pos_of_mul_pos_right h hB.le
  let η := α+3*δ
  let β := α+2*δ
  have hβ : β < Real.pi/2 := by dsimp [β]; linarith
  have hη : β ≤ η := by dsimp [β,η]; linarith
  rw [add_assoc (Real.pi/2) α (3*δ)] at hanalytic_sector hasymptotic hR_bound
  let q := regularPart f a
  obtain ⟨hd, hK, hj⟩ := regularPart_spec (η := η) hγ (by dsimp [η]; positivity)
    hanalytic_right hanalytic_sector hasymptotic hR_bound
  have he (n : ℕ) (s : ℂ) (hs : s ∈ exterior γ η) :
      ‖q s - truncQ a n s‖ * ‖s‖^(n+2) ≤ B * σ^(n+1) * (n+1).factorial := by
    have hx := hasymptotic (n+1) s hs
    rw [truncQ_eq] at hx
    have heq : q s - truncQ a n s = R (n+1) s := by dsimp [q, regularPart]; linear_combination hx
    simpa only [heq, norm_mul, norm_pow] using (hR_bound (n+1) s hs).le
  let D := ball (0 : ℂ) (1/ρ)
  let g := borelGerm a
  let k := sectorBorel a q γ
  have hga : AnalyticOnNhd ℂ g D := fun t ht =>
    (borelGerm_spec a ha_bound (mem_ball_zero_iff.mp ht)).2
  have hka (t : ℂ) (ht : t ∈ borelSector β) : DifferentiableAt ℂ k t :=
    sectorBorel_diff a hγ hη (fun z hz => hd z (Or.inr hz)) hK ht.1 ht.2
  have hmatch (t : ℂ) (ht : t ∈ borelSector β) (ht' : t ∈ D) : g t = k t :=
    chart_match hγ hη hB hσ ha_bound (fun s hs => hd s (Or.inr hs)) hK he t ht
      (mem_ball_zero_iff.mp ht')
  classical
  let φ := D.piecewise g k
  have hg (t : ℂ) (ht : t ∈ D) : φ t = g t := piecewise_eq_of_mem _ _ _ ht
  have hk (t : ℂ) (ht : t ∈ borelSector β) : φ t = k t := by
    by_cases h : t ∈ D
    · exact (hg t h).trans (hmatch t ht h)
    · exact piecewise_eq_of_notMem _ _ _ h
  have hφ (t : ℂ) (ht : t ∈ D ∪ borelSector β) : DifferentiableAt ℂ φ t := by
    rcases ht with h | h
    · exact (hga t h).differentiableAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds h) hg)
    · exact (hka t h).congr_of_eventuallyEq
        (Filter.eventually_of_mem (borelSector_open.mem_nhds h) hk)
  have hlap (z : ℂ) (hz : 0 < z.re) :
      (∫ t in Ioi (0:ℝ), Complex.exp (-z*(t : ℂ)) * φ t) = f z - a 0 := by
    rw [← right_borel_laplace (fun s hs => hd s (Or.inl hs)) hj hz]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := ht
    dsimp only
    have harg : |((t : ℂ).arg)| < β := by
      rw [Complex.arg_ofReal_of_nonneg ht0.le, abs_zero]
      dsimp [β]
      positivity
    rw [hk _ ⟨Complex.ofReal_ne_zero.mpr ht0.ne', harg⟩]
    dsimp only [k, sectorBorel]; rw [chart_real ht0]
    congr 2
    apply inverseLine_indep (fun s hs => hd s (Or.inl hs)) hj one_pos
    exact div_pos (by positivity) ht0
  intro M hM hMM w hw
  obtain ⟨r, hr, hrd, hcover⟩ := strict_disk_cover hρ hα (by linarith) hp_lower hM hMM hroot
  have hc (u : ℂ) (hu : ‖u‖ < 1) : ‖rescale M u‖ ≤ r ∨ rescale M u ∈ borelSector β := by
    rcases hcover u hu with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.1, h.2.trans_le (by dsimp [β]; linarith)⟩
  apply expansion_of_borel f φ (a 0) hM w hw _ _ hlap
  · intro u hu
    apply hφ; exact (hc u hu).imp (fun h => mem_ball_zero_iff.mpr (h.trans_lt hrd)) id
  · intro ε hε
    let H := M*(Real.pi/2)
    obtain ⟨P,hP,hPS⟩ := sectorBorel_strip a hγ hβ.le hη hd hK hj hε
      (H := H) (by dsimp [H]; positivity)
    let F (t : ℂ) := φ t * (Real.exp (-ε*t.re) : ℝ)
    have hf : ContinuousOn F (closedBall 0 r) := by
      have hsub (t : ℂ) (ht : t ∈ closedBall 0 r) : t ∈ D :=
        mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp ht).trans_lt hrd)
      apply ContinuousOn.mul
        (fun t ht => (hφ t (Or.inl (hsub t ht))).continuousAt.continuousWithinAt)
      fun_prop
    obtain ⟨V,hV⟩ := (isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn hf
    refine ⟨max P V, hP.trans (le_max_left ..), fun u hu => ?_⟩
    rcases hc u hu with h | h
    · have hh := hV _ (mem_closedBall_zero_iff.mpr h)
      change ‖φ (rescale M u) * ((Real.exp (-ε*(rescale M u).re) : ℝ) : ℂ)‖ ≤ V at hh
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        neg_mul, Real.exp_neg, ← div_eq_mul_inv] at hh
      exact (div_le_iff₀ (Real.exp_pos _)).mp (hh.trans (le_max_right ..))
    · rw [hk _ h]
      refine (hPS _ h ?_).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le)
      have hh := (log_disk_coordinates hu).1
      simpa [rescale, H, Complex.im_ofReal_mul, abs_mul, abs_of_pos hM]
        using mul_le_mul_of_nonneg_left hh.le hM.le

@[expose] public section

/-- **Watson's inverse factorial expansion.** Let $A,B,\rho,\sigma,\gamma,\alpha,\delta$ and $p$ be
real numbers with $\alpha\ge 0$, $\delta\ge 0$, $\alpha<\pi/2$ and $1<|p|$. Let $S$ be the
sector $\{z\in\mathbb{C} : |z|>\gamma,\ |\arg z|\le\pi/2+\alpha+3\delta\}$, where $\arg$ is the
principal argument. Let $f$ be a complex function that is analytic at every point of the
half-plane $\{z : \mathrm{Re}\,z>0\}$ and at every point of $S$, let $a_0,a_1,\dots$ be complex
numbers with $|a_n|<A\rho^n n!$ for every $n\ge 0$, and let $R_0,R_1,\dots$ be complex functions
such that for every $n\ge 0$ and every $z\in S$
$$f(z)=\sum_{k=0}^{n}\frac{a_k}{z^k}+R_n(z)\qquad\text{and}\qquad|R_n(z)\,z^{n+1}|<B\sigma^n n!.$$
Suppose that $M_0$ is a real $x>0$ with
$$e^{-2\cos\alpha/(\rho x)}-2\cos\big(\sin\alpha/(\rho x)\big)e^{-\cos\alpha/(\rho x)}+1-p^2=0.$$
Then for every real $M$ with $0<M\le M_0$ and every complex $w$ with $\mathrm{Re}\,w\ge 0$ there
are complex numbers $b_0,b_1,\dots$ such that for every $z$ with $\mathrm{Re}\,z>0$ the series
$$\sum_{k=1}^{\infty}\frac{b_k}{(Mz+w+1)(Mz+w+2)\cdots(Mz+w+k)}$$
converges absolutely and its sum is $f(z)-b_0$.

Any positive root $M_0$ works, not only the largest one, and no separate upper
bound $p<1+e^{-\pi\cot\alpha}$ is needed. Watson's theorem as stated in the source is the
special case $A,B,\rho,\sigma,\alpha,\delta>0$, $\gamma\ge 0$, $\alpha+3\delta<\pi/2$,
$1<p<1+e^{-\pi\cot\alpha}$, with $M_0$ the largest positive root.

Source: https://cs.uwaterloo.ca/journals/JIS/VOL25/Schumacher/schu9.tex, lines 370-417.
Source-file SHA-256: 41dc7a8e6903712c9106e5b139863125b6ce0b5db3b2dd7a7667a5e5182736f3.
Source-text SHA-256: 72031b9f6cb272bda550d3477e59119fbd192f4b8613d31404d26b6d101f86d5.
Stable grounded ID: jis_grounded_89b21b7605c15f787377247f.
Use accounting (corrected): 4 mentions / 1 paper / 1 proof use.
Scope exclusion: excludes the `M = 1, w = 0` specialization and the later Stirling-coefficient
theorem.
-/
theorem watson_inverse_factorial_series
    (f : ℂ → ℂ) (a : ℕ → ℂ) (R : ℕ → ℂ → ℂ)
    (A B ρ σ γ α δ p M₀ : ℝ)
    (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (hangle : α < Real.pi / 2)
    (hp_lower : 1 < |p|)
    (hanalytic_right : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re})
    (hanalytic_sector : AnalyticOnNhd ℂ f
      {z : ℂ | γ < ‖z‖ ∧ |Complex.arg z| ≤ Real.pi / 2 + α + 3 * δ})
    (hasymptotic : ∀ n : ℕ, ∀ z : ℂ,
      z ∈ {u : ℂ | γ < ‖u‖ ∧ |Complex.arg u| ≤ Real.pi / 2 + α + 3 * δ} →
      f z = ∑ k ∈ Finset.range (n + 1), a k / z ^ k + R n z)
    (ha_bound : ∀ n : ℕ, ‖a n‖ < A * ρ ^ n * n.factorial)
    (hR_bound : ∀ n : ℕ, ∀ z : ℂ,
      z ∈ {u : ℂ | γ < ‖u‖ ∧ |Complex.arg u| ≤ Real.pi / 2 + α + 3 * δ} →
      ‖R n z * z ^ (n + 1)‖ < B * σ ^ n * n.factorial)
    (hM₀ : M₀ ∈
      {x : ℝ | 0 < x ∧
        Real.exp (-(2 * Real.cos α) / (ρ * x)) -
          2 * Real.cos (Real.sin α / (ρ * x)) *
            Real.exp (-Real.cos α / (ρ * x)) + 1 - p ^ 2 = 0}) :
    ∀ M : ℝ, 0 < M → M ≤ M₀ → ∀ w : ℂ, 0 ≤ w.re →
      ∃ b : ℕ → ℂ, ∀ z : ℂ, 0 < z.re →
        Summable (fun k : ℕ =>
          ‖b (k + 1) /
            ∏ j ∈ Finset.range (k + 1),
              ((M : ℂ) * z + w + ((j + 1 : ℕ) : ℂ))‖) ∧
        HasSum
          (fun k : ℕ =>
            b (k + 1) /
              ∏ j ∈ Finset.range (k + 1),
                ((M : ℂ) * z + w + ((j + 1 : ℕ) : ℂ)))
          (f z - b 0) := by
  intro M hM hMM w hw
  rcases hα.eq_or_lt with rfl | hα
  · -- `α = 0` admits no root with `1 < |p|`: the root equation reads `(E - 1) ^ 2 = p ^ 2`
    -- with `0 < E < 1`.
    exfalso
    obtain ⟨hM0, hroot⟩ := hM₀
    have hA : 0 < A := by simpa using (norm_nonneg _).trans_lt (ha_bound 0)
    have hρ : 0 < ρ := by
      have h := (norm_nonneg _).trans_lt (ha_bound 1)
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at h
      exact pos_of_mul_pos_right h hA.le
    have hx : 0 < ρ * M₀ := mul_pos hρ hM0
    set E := Real.exp (-1 / (ρ * M₀)) with hEdef
    have h1 : Real.exp (-(2 * Real.cos 0) / (ρ * M₀)) = E ^ 2 := by
      rw [Real.cos_zero, sq, ← Real.exp_add]; congr 1; ring
    have h2 : Real.cos (Real.sin 0 / (ρ * M₀)) = 1 := by
      rw [Real.sin_zero, zero_div, Real.cos_zero]
    have h3 : Real.exp (-Real.cos 0 / (ρ * M₀)) = E := by rw [Real.cos_zero]
    rw [h1, h2, h3] at hroot
    have hE0 : 0 < E := Real.exp_pos _
    have hE1 : E < 1 := by
      have h := Real.exp_lt_exp.mpr (div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hx)
      rwa [Real.exp_zero] at h
    have hp2 : 1 < p ^ 2 := by nlinarith [sq_abs p, abs_nonneg p]
    nlinarith [mul_pos hE0 (by linarith : (0 : ℝ) < 2 - E)]
  -- Shrink `γ` to `max γ 0` and `δ` so that `α + 3δ < π/2`; both shrink the sector.
  let δ' := min δ ((Real.pi / 2 - α) / 4)
  have hδ' : 0 ≤ δ' := le_min hδ (by linarith)
  have hδ'le : δ' ≤ δ := min_le_left _ _
  have hangle' : α + 3 * δ' < Real.pi / 2 := by
    have := min_le_right δ ((Real.pi / 2 - α) / 4); linarith
  have hsub : {u : ℂ | max γ 0 < ‖u‖ ∧ |Complex.arg u| ≤ Real.pi / 2 + α + 3 * δ'} ⊆
      {u : ℂ | γ < ‖u‖ ∧ |Complex.arg u| ≤ Real.pi / 2 + α + 3 * δ} :=
    fun u hu => ⟨(le_max_left _ _).trans_lt hu.1, hu.2.trans (by linarith)⟩
  exact watson_inverse_factorial_series_of_root f a R A B ρ σ (max γ 0) α δ' p M₀
    (le_max_right _ _) hα hδ' hangle' hp_lower hanalytic_right (hanalytic_sector.mono hsub)
    (fun n z hz => hasymptotic n z (hsub hz)) ha_bound (fun n z hz => hR_bound n z (hsub hz))
    hM₀.2 M hM hMM w hw

end

end MetaMathlibExt
