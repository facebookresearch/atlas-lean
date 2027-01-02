/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseenModel
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import MathlibExt.Analysis.GilPelaez

/-!
# A smoothing inequality for the distance to the normal distribution function

For a probability measure on the real line with finite mean, `abs_cdf_sub_normalCDF_le` bounds the
distance between its distribution function and the standard normal one, at every point, by the
integral over `(0, ∞)` of any integrable function that dominates `kernelError` at `T` and at `-T`,
for some `T > 0`. The quantity `kernelError` compares the characteristic function of the measure,
multiplied by `smoothingKernel` on `(0, 1)`, with `normalCharFun`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set BerryEsseenModel
open scoped Topology

namespace MathlibExt.Probability.BerryEsseenUpperBound

/-- **Smoothing kernel.** The complex-valued function
$$K(t) = (1 - t) - i\left(\frac1\pi + (1 - t)\frac{\cos(\pi t)}{\sin(\pi t)}\right)$$
of a real variable $t$. It is used on the open interval $(0, 1)$, where $\sin(\pi t) \ne 0$. Up to
normalization and complex conjugation this is the smoothing kernel of H. Prawitz (1972) (not read;
unverified). -/
noncomputable def smoothingKernel (t : ℝ) : ℂ :=
  ((1 - t : ℝ) : ℂ) - ((1 / π + (1 - t) * (cos (π * t) / sin (π * t)) : ℝ) : ℂ) * Complex.I

/-- **Characteristic function of the standard normal law.** The function $t \mapsto e^{-t^2/2}$ on
$\mathbb{R}$, as a real-valued function. -/
noncomputable def normalCharFun (t : ℝ) : ℝ := exp (-(t ^ 2) / 2)

/-- **Smoothing error at a frequency.** For a function $f : \mathbb{R} \to \mathbb{C}$ and real
numbers $T$ and $t \ne 0$, the number
$$\left|1_{(0,1)}(t)\,K(t)\,f(Tt) + i\,\frac{e^{-(Tt)^2/2}}{\pi t}\right|,$$
where $K$ is the smoothing kernel and $1_{(0,1)}$ is the indicator function of the open interval
$(0, 1)$. -/
noncomputable def kernelError (f : ℝ → ℂ) (T t : ℝ) : ℝ :=
  ‖(Ioo (0 : ℝ) 1).indicator smoothingKernel t * f (T * t) +
    (↑(normalCharFun (T * t) / (π * t)) : ℂ) * Complex.I‖

/-! ### The smoothing kernel and its integral against an exponential -/

/-- The complex number `exp (i x t)`. -/
private noncomputable def wave (x t : ℝ) : ℂ := Complex.exp (↑(x * t) * Complex.I)

/-- The real part of `K t * exp (i x t)`, where `K` is the smoothing kernel. -/
private noncomputable def kernelWave (x t : ℝ) : ℝ := (smoothingKernel t * wave x t).re

/-- The integral over `0 < t < 1` of the real part of `K t * exp (i x t)`, where `K` is the
smoothing kernel. -/
private noncomputable def kernelIntegral (x : ℝ) : ℝ := ∫ t in Ioo (0 : ℝ) 1, kernelWave x t

private lemma wave_add (x y t : ℝ) : wave (x + y) t = wave x t * wave y t := by
  simp [wave, add_mul, Complex.exp_add]

private lemma norm_wave (x t : ℝ) : ‖wave x t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- The real part of `K t * exp (i x t)` is
`(1 - t) * cos (x * t) + (1 / π + (1 - t) * cot (π * t)) * sin (x * t)`, with the cotangent written
as a quotient. -/
private lemma kernelWave_eq (x t : ℝ) : kernelWave x t = (1 - t) * cos (x * t) +
    (1 / π + (1 - t) * (cos (π * t) / sin (π * t))) * sin (x * t) := by
  simp [kernelWave, smoothingKernel, wave, -Complex.ofReal_mul, Complex.mul_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

private lemma sin_pi_mul_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < sin (π * t) :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht.1) (mul_lt_of_lt_one_right pi_pos ht.2)

/-- For `0 < t < 1`, the smoothing kernel satisfies `‖K t‖ * t ≤ 3`. -/
private lemma norm_smoothingKernel_mul_le {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖smoothingKernel t‖ * t ≤ 3 := by
  obtain ⟨hp, hl⟩ := ht
  have hs := sin_pi_mul_pos (t := t) ⟨hp, hl⟩
  have ht : t * (1 - t) ≤ sin (π * t) := by
    rcases le_total (π * t) (π / 2) with h | h
    · apply le_trans _ (mul_le_sin (mul_pos pi_pos hp).le h)
      rw [div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ pi_ne_zero]
      nlinarith
    · have h' := mul_le_sin (x := π - π * t) (by nlinarith [pi_pos]) (by linarith)
      rw [sin_pi_sub, ← mul_one_sub, div_mul_eq_mul_div, mul_left_comm,
        mul_div_cancel_left₀ _ pi_ne_zero] at h'
      nlinarith
  have hc : |(1 - t) * (cos (π * t) / sin (π * t))| * t ≤ 1 := by
    rw [abs_mul, abs_of_pos (sub_pos.mpr hl), abs_div, abs_of_pos hs, ← mul_div_assoc,
        div_mul_eq_mul_div, div_le_iff₀ hs, one_mul]
    calc (1 - t) * |cos (π * t)| * t
      _ ≤ (1 - t) * 1 * t := by gcongr; exact abs_cos_le_one _
      _ ≤ sin (π * t) := by linarith
  have hb : |1 / π + (1 - t) * (cos (π * t) / sin (π * t))| * t ≤ 2 := by
    apply le_trans (mul_le_mul_of_nonneg_right (abs_add_le _ _) hp.le)
    rw [add_mul, abs_of_pos (by positivity : 0 < 1 / π)]
    have h1 : (1 : ℝ) / π ≤ 1 := by rw [div_le_iff₀ pi_pos]; linarith [two_le_pi]
    nlinarith
  apply le_trans (mul_le_mul_of_nonneg_right (norm_sub_le _ _) hp.le)
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hl)]
  nlinarith

/-- For `0 < t < 1` and every real `x`, `‖K t * (exp (i x t) - 1)‖ ≤ 6 * |x|`. -/
private lemma norm_smoothingKernel_mul_wave_sub_one_le (x : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖smoothingKernel t * (wave x t - 1)‖ ≤ 6 * |x| := by
  have h : ‖wave x t - 1‖ ≤ 2 * |x * t| := by
    by_cases hl : |x * t| ≤ 1
    · simpa only [wave, Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs] using Complex.norm_exp_sub_one_le (x := ↑(x * t) * Complex.I)
        (by simpa using hl)
    · apply le_trans (norm_sub_le _ _)
      rw [norm_wave, norm_one]; linarith
  rw [abs_mul, abs_of_pos ht.1] at h
  rw [norm_mul]
  calc ‖smoothingKernel t‖ * ‖wave x t - 1‖
    _ ≤ ‖smoothingKernel t‖ * (2 * (|x| * t)) := by gcongr
    _ = 2 * |x| * (‖smoothingKernel t‖ * t) := by ring
    _ ≤ 2 * |x| * 3 := by gcongr; exact norm_smoothingKernel_mul_le ht
    _ = 6 * |x| := by ring

/-- For `0 < t < 1` and every real `x`, the real part of `K t * exp (i x t)` has absolute value at
most `6 * |x| + 1`. -/
private lemma norm_kernelWave_le (x : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖kernelWave x t‖ ≤ 6 * |x| + 1 := by
  have h := (Complex.abs_re_le_norm _).trans (norm_smoothingKernel_mul_wave_sub_one_le x ht)
  have hK : (smoothingKernel t).re = 1 - t := by
    rw [smoothingKernel, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
      mul_zero, sub_zero]
  rw [mul_sub, mul_one, Complex.sub_re, hK] at h
  rw [kernelWave, Real.norm_eq_abs, abs_le]
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  constructor <;> linarith [ht.1, ht.2]

private lemma integrableOn_kernelWave (x : ℝ) : IntegrableOn (kernelWave x) (Ioo 0 1) :=
  (integrable_const (6 * |x| + 1)).mono'
    (by unfold kernelWave wave smoothingKernel; fun_prop)
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ h => norm_kernelWave_le x h)

/-- For `0 < t < 1`, the real part of `K t * exp (i y t)` at `y = x + 2 * π` minus the one at
`y = x` is `2 * (1 - t) * cos ((x + 2 * π) * t) + (sin ((x + 2 * π) * t) - sin (x * t)) / π`. -/
private lemma kernelWave_add_two_pi_sub (x : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    kernelWave (x + 2 * π) t - kernelWave x t = 2 * (1 - t) * cos ((x + 2 * π) * t) +
      (sin ((x + 2 * π) * t) - sin (x * t)) / π := by
  have htr : (cos (π * t) / sin (π * t)) * (sin ((x + 2 * π) * t) - sin (x * t)) =
      cos ((x + 2 * π) * t) + cos (x * t) := by
    rw [sin_sub_sin, cos_add_cos, show ((x + 2 * π) * t - x * t) / 2 = π * t by ring]
    have hs := (sin_pi_mul_pos ht).ne'
    field_simp
  rw [kernelWave_eq, kernelWave_eq]
  linear_combination (1 - t) * htr

private lemma setIntegral_sin (x : ℝ) : (∫ t in Ioo (0 : ℝ) 1, sin (x * t)) = (1 - cos x) / x := by
  by_cases h : x = 0
  · simp [h]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -cos (x * t) / x)]
  · simp; ring
  · intro t _
    exact (((((hasDerivAt_id' t).const_mul x).cos).neg).div_const x).congr_deriv
      (by field_simp)
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma setIntegral_one_sub_mul_cos (x : ℝ) (h : x ≠ 0) :
    (∫ t in Ioo (0 : ℝ) 1, 2 * (1 - t) * cos (x * t)) = 2 * (1 - cos x) / x ^ 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => 2 * (1 - t) * sin (x * t) / x - 2 * cos (x * t) / x ^ 2)]
  · simp; ring
  · intro t _
    have a := (hasDerivAt_id' t).const_mul x
    have b' := ((hasDerivAt_id' t).const_sub (1 : ℝ)).const_mul 2
    exact (((b'.mul a.sin).div_const x).sub ((a.cos.const_mul 2).div_const (x ^ 2))).congr_deriv
      (by field_simp; ring)
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- For `y = x + 2 * π ≠ 0`, the kernel integral at `y` minus the one at `x` is
`2 * (1 - cos x) / y ^ 2 + ((1 - cos x) / y - (1 - cos x) / x) / π`, where a quotient by `x = 0` is
read as `0`. -/
private lemma kernelIntegral_add_two_pi_sub (x : ℝ) (hy : x + 2 * π ≠ 0) :
    kernelIntegral (x + 2 * π) - kernelIntegral x = 2 * (1 - cos x) / (x + 2 * π) ^ 2 +
      ((1 - cos x) / (x + 2 * π) - (1 - cos x) / x) / π := by
  have hi (y : ℝ) : IntegrableOn (fun t : ℝ => sin (y * t)) (Ioo 0 1) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  have hj : IntegrableOn (fun t : ℝ => 2 * (1 - t) * cos ((x + 2 * π) * t)) (Ioo 0 1) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  have hh : IntegrableOn (fun t : ℝ => (sin ((x + 2 * π) * t) - sin (x * t)) / π) (Ioo 0 1) :=
    ((hi (x + 2 * π)).sub (hi x)).div_const π
  unfold kernelIntegral
  rw [← integral_sub (integrableOn_kernelWave _) (integrableOn_kernelWave _),
    setIntegral_congr_fun measurableSet_Ioo (fun _ ht => kernelWave_add_two_pi_sub x ht),
    integral_add hj hh, integral_div,
    integral_sub (hi _) (hi _), setIntegral_sin, setIntegral_sin, setIntegral_one_sub_mul_cos _ hy,
    Real.cos_add_two_pi]

/-- For `x ≠ 0` and `x + 2 * π ≠ 0`, the kernel integral at `x + 2 * π` minus the one at `x` is
`-4 * π * (1 - cos x) / (x * (x + 2 * π) ^ 2)`. -/
private lemma kernelIntegral_add_two_pi_sub_eq (x : ℝ) (hx : x ≠ 0) (hy : x + 2 * π ≠ 0) :
    kernelIntegral (x + 2 * π) - kernelIntegral x =
      -4 * π * (1 - cos x) / (x * (x + 2 * π) ^ 2) := by
  rw [kernelIntegral_add_two_pi_sub x hy]
  field_simp
  ring

private lemma kernelIntegral_zero : kernelIntegral 0 = 1 / 2 := by
  have he : kernelWave 0 = fun t => 1 - t := by ext t; simp [kernelWave_eq]
  rw [kernelIntegral, he, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => t - t ^ 2 / 2)]
  · norm_num
  · intro t _
    exact ((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const 2)).congr_deriv (by ring)
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma kernelIntegral_neg_two_pi : kernelIntegral (-(2 * π)) = -(1 / 2) := by
  have hh : 2 * π ≠ 0 := by positivity
  have h := kernelIntegral_add_two_pi_sub 0 (by simp)
  rw [zero_add, kernelIntegral_zero, cos_zero, sub_self, mul_zero, zero_div, zero_div, zero_div,
    sub_self, zero_div, add_zero] at h
  have hsum : kernelIntegral (-(2 * π)) + kernelIntegral (2 * π) =
      2 * (1 - cos (2 * π)) / (2 * π) ^ 2 := by
    rw [kernelIntegral, kernelIntegral, ← integral_add (integrableOn_kernelWave _)
      (integrableOn_kernelWave _), ← setIntegral_one_sub_mul_cos _ hh]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t _
    dsimp only
    rw [kernelWave_eq, kernelWave_eq, neg_mul, Real.cos_neg, Real.sin_neg]
    ring
  rw [Real.cos_two_pi, sub_self, mul_zero, zero_div] at hsum
  linarith

/-! ### Comparison of the kernel integral with an indicator function -/

/-- The mean `(1 + exp (i s t)) / 2` of the numbers `1` and `exp (i s t)`. -/
private noncomputable def halfWave (s t : ℝ) : ℂ := (1 + wave s t) / 2

/-- The real part of `K t * (exp (i x t) - exp (i y t)) * ((1 + exp (i s t)) / 2) ^ n`. -/
private noncomputable def averagedDifference (s : ℝ) (n : ℕ) (x y t : ℝ) : ℝ :=
  (smoothingKernel t * (wave x t - wave y t) * halfWave s t ^ n).re

/-- For `s = 2 * π` or `s = -2 * π` and `0 < t < 1`, the number `(1 + exp (i s t)) / 2` has norm
less than `1`. -/
private lemma norm_halfWave_lt_one {s t : ℝ} (hs : s = 2 * π ∨ s = -(2 * π))
    (ht : t ∈ Ioo (0 : ℝ) 1) : ‖halfWave s t‖ < 1 := by
  have hc : cos (s * t) < 1 := by
    have h : cos (2 * π * t) < 1 := by
      rw [mul_assoc, Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq (π * t), sq_pos_of_pos (sin_pi_mul_pos ht)]
    rcases hs with rfl | rfl
    · exact h
    · rwa [neg_mul, cos_neg]
  have he : ‖1 + wave s t‖ ^ 2 = 2 + 2 * cos (s * t) := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, wave, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    nlinarith [Real.sin_sq_add_cos_sq (s * t)]
  rw [halfWave, norm_div, Complex.norm_ofNat, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
  nlinarith

/-- For `s = 2 * π` or `s = -2 * π` and `0 < t < 1`, the averaged difference has absolute value at
most `6 * |x| + 6 * |y|`. -/
private lemma norm_averagedDifference_le {s : ℝ} (hs : s = 2 * π ∨ s = -(2 * π)) (n : ℕ) (x y : ℝ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ‖averagedDifference s n x y t‖ ≤ 6 * |x| + 6 * |y| := by
  rw [averagedDifference, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_pow]
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (norm_halfWave_lt_one hs ht).le)).trans ?_
  rw [show wave x t - wave y t = (wave x t - 1) - (wave y t - 1) by ring, mul_sub]
  exact (norm_sub_le _ _).trans (add_le_add (norm_smoothingKernel_mul_wave_sub_one_le x ht)
    (norm_smoothingKernel_mul_wave_sub_one_le y ht))

/-- Let `s` be `2 * π` or `-2 * π`. If the difference of the kernel integrals at `x + m * s` and
`y + m * s` is at most the one at `x` and `y` for every natural number `m`, then the kernel integral
at `y` is at most the one at `x`. -/
private lemma kernelIntegral_le_of_shift {s : ℝ} (hs : s = 2 * π ∨ s = -(2 * π)) {x y : ℝ}
    (h : ∀ m : ℕ, kernelIntegral (x + m * s) - kernelIntegral (y + m * s) ≤
      kernelIntegral x - kernelIntegral y) : kernelIntegral y ≤ kernelIntegral x := by
  have hi (n : ℕ) (u v : ℝ) : IntegrableOn (averagedDifference s n u v) (Ioo 0 1) :=
    (integrable_const (6 * |u| + 6 * |v|)).mono'
      (by unfold averagedDifference halfWave smoothingKernel wave; fun_prop)
      ((ae_restrict_mem measurableSet_Ioo).mono fun _ ht => norm_averagedDifference_le hs n u v ht)
  have hb (n m : ℕ) : (∫ t in Ioo (0 : ℝ) 1, averagedDifference s n (x + m * s) (y + m * s) t) ≤
      kernelIntegral x - kernelIntegral y := by
    induction n generalizing m with
    | zero =>
      have he (u v t : ℝ) : averagedDifference s 0 u v t = kernelWave u t - kernelWave v t := by
        simp only [averagedDifference, pow_zero, mul_one, mul_sub, Complex.sub_re, kernelWave]
      simp only [he, integral_sub (integrableOn_kernelWave _) (integrableOn_kernelWave _)]
      exact h m
    | succ n ih =>
      have he (u v t : ℝ) : averagedDifference s (n + 1) u v t =
          (averagedDifference s n u v t + averagedDifference s n (u + s) (v + s) t) / 2 := by
        unfold averagedDifference
        rw [wave_add, wave_add, ← Complex.add_re, ← Complex.div_ofNat_re]
        congr 1
        rw [pow_succ, halfWave]
        ring
      simp only [he, integral_div, integral_add (hi _ _ _) (hi _ _ _)]
      have ih' := ih (m + 1)
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, ← add_assoc] at ih'
      linarith [ih m]
  have hl : Tendsto (fun n => ∫ t in Ioo (0 : ℝ) 1, averagedDifference s n x y t) atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioo (0 : ℝ) 1))
      (F := fun n => averagedDifference s n x y) (f := fun _ => 0) (fun _ => 6 * |x| + 6 * |y|)
      (fun n => (hi n x y).aestronglyMeasurable) (integrable_const _)
      (fun n => (ae_restrict_mem measurableSet_Ioo).mono fun _ ht =>
        norm_averagedDifference_le hs n x y ht)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hh := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
          (norm_halfWave_lt_one hs ht)).const_mul (smoothingKernel t * (wave x t - wave y t))
        simpa only [averagedDifference, mul_zero, Complex.zero_re, Function.comp_def] using
          (Complex.continuous_re.tendsto _).comp hh)
    simpa using hlim
  apply sub_nonneg.mp
  exact le_of_tendsto hl (Eventually.of_forall fun n => by simpa using hb n 0)

/-- For every real `x`, the indicator of `0 ≤ x` is at most `1 / 2` plus the kernel integral at `x`.
-/
private lemma indicator_le_half_add_kernelIntegral (x : ℝ) :
    (if 0 ≤ x then (1 : ℝ) else 0) ≤ 1 / 2 + kernelIntegral x := by
  have hp := Real.pi_pos
  split_ifs with hx
  · rcases hx.eq_or_lt with rfl | hx
    · rw [kernelIntegral_zero]; norm_num
    have ha : kernelIntegral 0 ≤ kernelIntegral x := by
      apply kernelIntegral_le_of_shift (s := 2 * π) (.inl rfl)
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, ← add_assoc]
        have h1 := kernelIntegral_add_two_pi_sub_eq (x + m * (2 * π)) (by positivity)
          (by positivity)
        have h2 := kernelIntegral_add_two_pi_sub (0 + m * (2 * π)) (by positivity)
        rw [zero_add, Real.cos_nat_mul_two_pi, sub_self] at h2
        simp only [mul_zero, zero_div, sub_self] at h2
        rw [zero_add] at *
        have h3 :
            kernelIntegral (x + m * (2 * π) + 2 * π) - kernelIntegral (x + m * (2 * π)) ≤ 0 := by
          rw [h1]
          have := sub_nonneg.mpr (Real.cos_le_one (x + m * (2 * π)))
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) this) (by positivity)
        linarith
    rw [kernelIntegral_zero] at ha
    linarith
  · have ha : kernelIntegral (-(2 * π)) ≤ kernelIntegral x := by
      apply kernelIntegral_le_of_shift (s := -(2 * π)) (.inr rfl)
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, ← add_assoc]
        have hm : 0 ≤ (m : ℝ) * (2 * π) := by positivity
        have h1 (u : ℝ) (hu : u < 0) : kernelIntegral (u + -(2 * π)) ≤ kernelIntegral u := by
          have hv : u + -(2 * π) < 0 := by linarith
          have h' := kernelIntegral_add_two_pi_sub_eq (u + -(2 * π)) hv.ne (by linarith)
          rw [add_assoc _ (-(2 * π)) (2 * π), neg_add_cancel, add_zero] at h'
          apply sub_nonneg.mp
          rw [h']
          exact div_nonneg_of_nonpos
            (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sub_nonneg.mpr (cos_le_one _)))
            (mul_nonpos_of_nonpos_of_nonneg hv.le (sq_nonneg _))
        have h2 := kernelIntegral_add_two_pi_sub_eq (-(2 * π) + m * -(2 * π) + -(2 * π))
          (by rw [mul_neg]; linarith) (by rw [mul_neg]; linarith)
        have h3 : -(2 * π) + m * -(2 * π) + -(2 * π) = -(((m + 2 : ℕ) : ℝ) * (2 * π)) := by
          push_cast; ring
        rw [add_assoc _ (-(2 * π)) (2 * π), neg_add_cancel, add_zero, h3, cos_neg,
          cos_nat_mul_two_pi, sub_self, mul_zero, zero_div, ← h3] at h2
        linarith [h1 (x + m * -(2 * π)) (by rw [mul_neg]; linarith)]
    rw [kernelIntegral_neg_two_pi] at ha
    linarith

/-! ### The smoothing inequality for a distribution function -/

/-- The integral over `0 < t < 1` of the real part of `K t * exp (-i T x t) * f (T t)`, where `K` is
the smoothing kernel. -/
private noncomputable def kernelTransform (f : ℝ → ℂ) (T x : ℝ) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, (smoothingKernel t * wave (-(T * x)) t * f (T * t)).re

/-- For a probability measure `ν` with finite mean, the real part of `K t * exp (i T (y - x) t)` is
integrable in the pair `(y, t)` with respect to the product of `ν` and the Lebesgue measure on
`(0, 1)`. -/
private lemma integrable_kernelWave_prod {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hi : Integrable id ν) (x T : ℝ) : Integrable (fun p : ℝ × ℝ => kernelWave (T * (p.1 - x)) p.2)
      (ν.prod (volume.restrict (Ioo 0 1))) := by
  have h : Integrable (fun y : ℝ => 6 * |T * (y - x)| + 1) ν :=
    ((((hi.sub (integrable_const x)).const_mul T).abs).const_mul 6).add (integrable_const _)
  apply (h.comp_fst (volume.restrict (Ioo (0 : ℝ) 1))).mono'
    (by unfold kernelWave smoothingKernel wave; fun_prop)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem measurableSet_Ioo)] with p hp
  exact norm_kernelWave_le _ hp

/-- For a probability measure `ν`, the `ν`-mean of the real part of `K t * exp (i T (y - x) t)` as a
function of `y` is the real part of `K t * exp (-i T x t) * f (T t)`, where `f` is the
characteristic function of `ν`. -/
private lemma integral_kernelWave {ν : Measure ℝ} [IsProbabilityMeasure ν] (x T t : ℝ) :
    (∫ y, kernelWave (T * (y - x)) t ∂ν) =
      (smoothingKernel t * wave (-(T * x)) t * charFun ν (T * t)).re := by
  have he (y : ℝ) : kernelWave (T * (y - x)) t =
      (smoothingKernel t * wave (-(T * x)) t * wave (T * t) y).re := by
    rw [kernelWave, mul_sub, sub_eq_neg_add, wave_add, ← mul_assoc]
    unfold wave
    rw [show T * y * t = T * t * y by ring]
  have hi : Integrable (wave (T * t)) ν :=
    (integrable_const (1 : ℝ)).mono' (by unfold wave; fun_prop)
      (ae_of_all _ fun _ => (norm_wave _ _).le)
  have ht := integral_re (hi.const_mul (smoothingKernel t * wave (-(T * x)) t))
  simp only [RCLike.re_eq_complex_re, integral_const_mul] at ht
  have hw : charFun ν (T * t) = ∫ y, wave (T * t) y ∂ν := by simp [charFun_apply_real, wave]
  simp only [he, hw]
  exact ht

/-- For a probability measure `ν` with finite mean, the kernel transform of its characteristic
function at `T` and `x` is the `ν`-mean of the kernel integral at `T * (y - x)`. -/
private lemma kernelTransform_charFun {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hi : Integrable id ν) (x T : ℝ) :
    kernelTransform (charFun ν) T x = ∫ y, kernelIntegral (T * (y - x)) ∂ν := by
  simp only [kernelTransform, ← integral_kernelWave]
  exact (integral_integral_swap (f := fun y t => kernelWave (T * (y - x)) t)
    (integrable_kernelWave_prod hi x T)).symm

/-- Let `ν` be a probability measure with finite mean and `s` a measurable set with
`0 ≤ T * (y - x)` for every `y ∈ s`. Then `ν s` is at most `1 / 2` plus the kernel transform of the
characteristic function of `ν` at `T` and `x`. -/
private lemma measureReal_le_half_add_kernelTransform {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hi : Integrable id ν) (x T : ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    (h : ∀ y ∈ s, 0 ≤ T * (y - x)) : ν.real s ≤ 1 / 2 + kernelTransform (charFun ν) T x := by
  have ha : Integrable (fun y => kernelIntegral (T * (y - x))) ν :=
    (integrable_kernelWave_prod hi x T).integral_prod_left
  rw [kernelTransform_charFun hi, ← integral_indicator_one hs]
  have hc : ∫ _ : ℝ, (1 / 2 : ℝ) ∂ν = 1 / 2 := by simp
  rw [← hc, ← integral_add (integrable_const _) ha]
  apply integral_mono ((integrable_const _).indicator hs) ((integrable_const _).add ha)
  intro y
  refine le_trans ?_ (indicator_le_half_add_kernelIntegral (T * (y - x)))
  by_cases hy : y ∈ s
  · rw [indicator_of_mem hy, ite_eq_left (h y hy)]; rfl
  · rw [indicator_of_notMem hy]; split <;> norm_num

/-- For a probability measure `ν` with finite mean and `0 < T`, both `F x` and `1 - F x`, where `F`
is the distribution function of `ν`, are at most `1 / 2` plus the kernel transform of the
characteristic function of `ν`, taken at `-T` for the first and at `T` for the second. -/
private lemma cdf_le_half_add_kernelTransform {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hi : Integrable id ν) (x : ℝ) {T : ℝ} (hT : 0 < T) :
    cdf ν x ≤ 1 / 2 + kernelTransform (charFun ν) (-T) x ∧
      1 - cdf ν x ≤ 1 / 2 + kernelTransform (charFun ν) T x := by
  rw [cdf_eq_real]
  constructor
  · exact measureReal_le_half_add_kernelTransform hi x (-T) measurableSet_Iic fun y hy =>
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr hy)
  · rw [← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]
    exact measureReal_le_half_add_kernelTransform hi x T measurableSet_Ioi fun y hy =>
      mul_nonneg hT.le (sub_nonneg.mpr (le_of_lt hy))

/-! ### Fourier inversion for the normal distribution function -/

/-- **Integrability of a scaled Gaussian.** For every real $T > 0$, the function
$t \mapsto e^{-(Tt)^2/2}$ is integrable on $\mathbb{R}$. This is Mathlib's
`integrable_exp_neg_mul_sq` for $b = T^2/2$. -/
theorem integrable_normalCharFun_mul {T : ℝ} (hT : 0 < T) :
    Integrable (fun t => normalCharFun (T * t)) := by
  convert integrable_exp_neg_mul_sq (b := T ^ 2 / 2) (by positivity) using 1
  ext x
  rw [normalCharFun]
  congr 1
  ring

/-- The function `exp (-(T * t) ^ 2 / 2) * sin (T * x * t) / (π * t)` of `t`, with value `0` at
`t = 0`. -/
private noncomputable def inversionIntegrand (T x t : ℝ) : ℝ :=
  normalCharFun (T * t) * sin (T * x * t) / (π * t)

private lemma integrable_inversionIntegrand (x : ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (inversionIntegrand T x) := by
  refine ((integrable_normalCharFun_mul hT).mul_const (|T * x| / π)).mono'
    (by apply Measurable.aestronglyMeasurable; unfold inversionIntegrand normalCharFun; fun_prop) ?_
  filter_upwards with t
  have hg : 0 < normalCharFun (T * t) := by unfold normalCharFun; positivity
  rw [inversionIntegrand, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos hg,
    abs_of_pos pi_pos]
  by_cases ht : t = 0
  · subst t; rw [abs_zero, mul_zero π, div_zero]; positivity
  have h := Real.abs_sin_le_abs (x := T * x * t)
  rw [abs_mul] at h
  field_simp
  rw [mul_comm |t|, show T * t * x = T * x * t by ring]
  exact h

/-- For `0 < T`, `Φ x - 1 / 2` is the integral of
`exp (-(T * t) ^ 2 / 2) * sin (T * x * t) / (π * t)` over `0 < t`. -/
private lemma normalCDF_sub_half_eq_setIntegral (x : ℝ) {T : ℝ} (hT : 0 < T) :
    normalCDF x - 1 / 2 = ∫ t in Ioi (0 : ℝ), inversionIntegrand T x t := by
  have h1 : Tendsto (fun S => ∫ t in (0 : ℝ)..S, inversionIntegrand 1 x t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), inversionIntegrand 1 x t)) :=
    intervalIntegral_tendsto_integral_Ioi 0
      (integrable_inversionIntegrand x one_pos).integrableOn tendsto_id
  have h2 (t : ℝ) : (Complex.exp (-(t * x) * Complex.I) * charFun (gaussianReal 0 1) t).im / t =
      -π * inversionIntegrand 1 x t := by
    have hg : charFun (gaussianReal 0 1) t = (normalCharFun t : ℂ) := by
      rw [charFun_gaussianReal, normalCharFun, Complex.ofReal_exp]
      simp [neg_div]
    rw [hg, Complex.im_mul_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
      Complex.exp_ofReal_mul_I_im, sin_neg, inversionIntegrand, one_mul, one_mul, mul_comm x t]
    field_simp
  have h3 := MathlibExt.Analysis.GilPelaez.tendsto_gilPelaez (μ := gaussianReal 0 1)
    (standardGaussian_isStandardized.third_moment.integrable (by norm_num)) x
  simp only [h2, intervalIntegral.integral_const_mul] at h3
  have h4 := tendsto_nhds_unique h3 (((h1.const_mul (-π)).const_mul π⁻¹).const_add (1 / 2))
  have h5 : (gaussianReal 0 1).real (Ioi x) = 1 - normalCDF x := by
    rw [normalCDF, cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]
  have h6 : (∫ t in Ioi (0 : ℝ), inversionIntegrand T x t) =
      ∫ t in Ioi (0 : ℝ), inversionIntegrand 1 x t := by
    have h := integral_comp_mul_left_Ioi (inversionIntegrand 1 x) 0 hT
    rw [mul_zero, smul_eq_mul] at h
    rw [← mul_inv_cancel_left₀ hT.ne' (∫ t in Ioi (0 : ℝ), inversionIntegrand 1 x t), ← h,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [inversionIntegrand, one_mul]
    rw [show x * (T * t) = T * x * t by ring]
    field_simp
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [measureReal_congr Ioi_ae_eq_Ici.symm, h5] at h4
  rw [h6]
  have h7 : π⁻¹ * (-π * ∫ t in Ioi (0 : ℝ), inversionIntegrand 1 x t) =
      -∫ t in Ioi (0 : ℝ), inversionIntegrand 1 x t := by
    field_simp
  linarith

/-! ### Distance to the normal distribution function -/

/-- Let `ν` be a probability measure with finite mean, `T ≠ 0`, and `E` integrable on `(0, ∞)`, with
`E t` at least the smoothing error of the characteristic function of `ν` at `T` and `t` for every
`t > 0`. Then the kernel transform of that function at `T` and `x` plus the integral of the
inversion integrand at `T` and `x` over `0 < t` is at most the integral of `E`. -/
private lemma kernelTransform_add_le {ν : Measure ℝ} [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (x T : ℝ) (hT : T ≠ 0) {E : ℝ → ℝ} (hE : IntegrableOn E (Ioi 0))
    (hb : ∀ t : ℝ, 0 < t → kernelError (charFun ν) T t ≤ E t) :
    kernelTransform (charFun ν) T x + (∫ t in Ioi (0 : ℝ), inversionIntegrand T x t) ≤
      ∫ t in Ioi 0, E t := by
  let F (t : ℝ) := (smoothingKernel t * wave (-(T * x)) t * charFun ν (T * t)).re
  let S := Ioo (0 : ℝ) 1
  have hF : IntegrableOn F S := by
    have h : F = fun t => ∫ y, kernelWave (T * (y - x)) t ∂ν :=
      funext fun t => (integral_kernelWave x T t).symm
    rw [h]
    exact (integrable_kernelWave_prod hi x T).integral_prod_right
  have hF' : IntegrableOn (S.indicator F) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr hF).integrableOn
  have hS : Ioi (0 : ℝ) ∩ Ioo 0 1 = S := inter_eq_self_of_subset_right Ioo_subset_Ioi_self
  have hh : (∫ t in Ioi (0 : ℝ), S.indicator F t) = kernelTransform (charFun ν) T x := by
    rw [setIntegral_indicator measurableSet_Ioo, hS]; rfl
  have hg : Integrable (inversionIntegrand T x) := by
    rcases hT.lt_or_gt with h | h
    · have he : inversionIntegrand T x = -inversionIntegrand (-T) x := by
        ext t; simp [inversionIntegrand, normalCharFun, neg_mul, neg_div]
      rw [he]; exact (integrable_inversionIntegrand x (neg_pos.mpr h)).neg
    · exact integrable_inversionIntegrand x h
  rw [← hh, ← integral_add hF' hg.integrableOn]
  apply setIntegral_mono_on (hF'.add hg.integrableOn) hE measurableSet_Ioi
  intro t ht
  have hid : S.indicator F t =
      (S.indicator smoothingKernel t * charFun ν (T * t) * wave (-(T * x)) t).re := by
    by_cases hs : t ∈ S
    · rw [indicator_of_mem hs, indicator_of_mem hs, mul_right_comm]
    · rw [indicator_of_notMem hs, indicator_of_notMem hs, zero_mul, zero_mul, Complex.zero_re]
  have him : (↑(normalCharFun (T * t) / (π * t)) * Complex.I * wave (-(T * x)) t).re =
      inversionIntegrand T x t := by
    rw [Complex.mul_re, wave, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      neg_mul, sin_neg]
    rw [Complex.mul_re, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, inversionIntegrand]
    ring
  change S.indicator F t + inversionIntegrand T x t ≤ E t
  rw [hid, ← him, ← Complex.add_re, ← add_mul]
  refine le_trans (Complex.re_le_norm _) ?_
  rw [norm_mul, norm_wave, mul_one]
  exact hb t ht

/-- **Smoothing inequality for the distance to the normal distribution function.** Let $\nu$ be a
probability measure on $\mathbb{R}$ with finite mean and characteristic function $f$, let $T > 0$,
and let $E$ be integrable on $(0, \infty)$. Suppose that for $s = T$ and for $s = -T$, and for every
$t > 0$, the smoothing error of $f$ at $s$ and $t$ is at most $E(t)$. Then for every real $x$,
$$|F_\nu(x) - \Phi(x)| \le \int_0^\infty E(t)\,dt,$$
where $F_\nu$ is the distribution function of $\nu$ and $\Phi$ is the standard normal distribution
function.

A smoothing inequality of the type of H. Prawitz (1972) (not read; unverified); the proof is derived
here. -/
theorem abs_cdf_sub_normalCDF_le {ν : Measure ℝ} [IsProbabilityMeasure ν] (hi : Integrable id ν)
    {T : ℝ} (hT : 0 < T) {E : ℝ → ℝ} (hE : IntegrableOn E (Ioi 0))
    (hb : ∀ s : ℝ, |s| = T → ∀ t : ℝ, 0 < t → kernelError (charFun ν) s t ≤ E t) (x : ℝ) :
    |cdf ν x - normalCDF x| ≤ ∫ t in Ioi 0, E t := by
  have hm := kernelTransform_add_le hi x (-T) (neg_ne_zero.mpr hT.ne') hE
    (hb _ (by rw [abs_neg, abs_of_pos hT]))
  have hp := kernelTransform_add_le hi x T hT.ne' hE (hb _ (abs_of_pos hT))
  have hn : inversionIntegrand (-T) x = -inversionIntegrand T x := by
    ext t; simp [inversionIntegrand, normalCharFun, neg_div]
  simp only [hn, Pi.neg_apply, integral_neg, ← normalCDF_sub_half_eq_setIntegral x hT] at hm hp
  obtain ⟨h₁, h₂⟩ := cdf_le_half_add_kernelTransform hi x hT
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end MathlibExt.Probability.BerryEsseenUpperBound
