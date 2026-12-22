/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cauchy–Poisson waves in deep water

A real Schwartz elevation generates a linear gravity wave starting from rest.

## i. Overview

The horizontal Fourier variable is angular wavenumber, not cycles per unit length.
The real part of each complex mode gives the cosine kernel. Its amplitude has all
polynomial moments, even after the change of frequency scale. We use them for the
spatial derivatives, the free-surface conditions and decay at depth.

## ii. Key results

* `FluidDynamics.cauchyPoisson_initialElevation`: the deep-water solution for initial rest.

## iii. Table of contents

* A. Cosine inversion
* B. Depth and horizontal derivatives
* C. Time derivatives
* D. The initial-value problem

## iv. References

* [H. Lamb, *Hydrodynamics* (6th ed., Arts. 227–228, 238,
  pp. 363–365, 384)][lamb1932hydrodynamics] (not read; unverified).

## A. Cosine inversion
-/

public section

namespace FluidDynamics

open Real MeasureTheory Set Filter
open scoped Topology FourierTransform SchwartzMap

noncomputable section

/-- Complex Fourier amplitude of the initial elevation, rescaled to angular wavenumber. -/
private def spectrum (f : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.smulOfNeZero ℝ ℝ (2 * π)⁻¹ (by positivity)).toContinuousLinearEquiv
    (𝓕 (f.postcompCLM Complex.ofRealCLM))

/-- Real oscillation at position `x` with complex amplitude `z` and wavenumber `k`. -/
private def mode (z : ℂ) (k x : ℝ) : ℝ := (Complex.exp (↑(k * x) * Complex.I) * z).re

private lemma mode_bound (z : ℂ) (k x : ℝ) : |mode z k x| ≤ ‖z‖ := by
  unfold mode
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma cosine_mode (f : 𝓢(ℝ, ℝ)) (k x : ℝ) :
    (∫ s : ℝ, f s * cos (k * (x - s))) = mode (spectrum f k) k x := by
  let F := f.postcompCLM Complex.ofRealCLM
  change _ = mode (𝓕 (F : ℝ → ℂ) ((2 * π)⁻¹ * k)) k x
  unfold mode
  rw [fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul, ← integral_const_mul]
  have hi : Integrable (fun s : ℝ => Complex.exp (↑(k * x) * Complex.I) *
      (Complex.exp (↑(-2 * π * s * ((2 * π)⁻¹ * k)) * Complex.I) * F s)) := by
    refine F.integrable.mono (by fun_prop) (Eventually.of_forall fun s => ?_)
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
  refine Eq.trans ?_ (integral_re hi)
  apply integral_congr_ae
  filter_upwards with s
  change f s * _ = (Complex.exp _ * (Complex.exp _ * (f s : ℂ))).re
  rw [← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    show k * x + -2 * π * s * ((2 * π)⁻¹ * k) = k * (x - s) by field_simp; ring]
  rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma cosine_inversion (f : 𝓢(ℝ, ℝ)) (x : ℝ) :
    (1 / π) * (∫ k in Ioi (0 : ℝ), mode (spectrum f k) k x) = f x := by
  let F := f.postcompCLM Complex.ofRealCLM
  let A := 𝓕 F
  let B := fun k => mode (spectrum f k) k x
  have hi : Integrable B := by
    refine (spectrum f).integrable.mono (by unfold B mode; fun_prop) ?_
    exact Eventually.of_forall fun k => by rw [Real.norm_eq_abs]; exact mode_bound _ _ _
  have hev (k : ℝ) : B (-k) = B k := by
    unfold B
    rw [← cosine_mode, ← cosine_mode]
    simp only [neg_mul, cos_neg]
  have hhalf : (∫ k : ℝ, B k) = 2 * ∫ k in Ioi (0 : ℝ), B k := by
    have hn := integral_comp_neg_Ioi 0 B
    simp only [hev, neg_zero] at hn
    rw [← integral_add_compl measurableSet_Ioi hi, compl_Ioi, ← hn, two_mul]
  have hiA : Integrable (fun u : ℝ => Complex.exp (↑(-2 * π * u * -x) * Complex.I) * A u) := by
    refine A.integrable.mono (by fun_prop) (Eventually.of_forall fun u => ?_)
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
  have hinv : (∫ u : ℝ, B (2 * π * u)) = f x := by
    have h := congrFun (F.continuous.fourierInv_fourier_eq F.integrable A.integrable) x
    rw [fourierInv_eq_fourier_neg, fourier_real_eq_integral_exp_smul] at h
    simp only [smul_eq_mul] at h
    have he : (∫ u, Complex.exp (↑(-2 * π * u * -x) * Complex.I) * A u) = F x := h
    have hr := integral_re hiA
    rw [he] at hr
    refine Eq.trans ?_ hr
    apply integral_congr_ae
    filter_upwards with u
    change mode (A ((2 * π)⁻¹ * (2 * π * u))) (2 * π * u) x =
      (Complex.exp (↑(-2 * π * u * -x) * Complex.I) * A u).re
    rw [inv_mul_cancel_left₀ (by positivity : 2 * π ≠ 0),
      show -2 * π * u * -x = 2 * π * u * x by ring]
    rfl
  rw [Measure.integral_comp_mul_left B, hhalf, abs_of_pos (by positivity), smul_eq_mul] at hinv
  change (1 / π) * (∫ k in Ioi (0 : ℝ), B k) = f x
  rw [← hinv]
  ring

/-! ## B. Depth and horizontal derivatives -/

/-- Continue the exponential linearly on the dry side, keeping a global derivative bound.
Only the restriction to nonpositive heights enters the solution. -/
private def depth (k y : ℝ) := if y ≤ 0 then exp (k * y) else 1 + k * y

private lemma depth_deriv (k y : ℝ) :
    HasDerivAt (depth k) (exp (k * min y 0) * k) y := by
  have hneg (z : ℝ) (hz : z ≤ 0) : depth k z = exp (k * z) := ite_eq_left hz
  have hpos (z : ℝ) (hz : 0 ≤ z) : depth k z = 1 + k * z := by
    rcases hz.eq_or_lt with h | h
    · simp [depth, ← h]
    · exact ite_eq_right h.not_ge
  have hl (hy : y ≤ 0) : HasDerivWithinAt (depth k) (exp (k * min y 0) * k) (Iic 0) y := by
    rw [min_eq_left hy]
    exact (hasDerivAt_const_mul k).exp.hasDerivWithinAt.congr_of_mem hneg hy
  have hr (hy : 0 ≤ y) : HasDerivWithinAt (depth k) (exp (k * min y 0) * k) (Ici 0) y := by
    rw [min_eq_right hy, mul_zero, exp_zero, one_mul]
    exact ((hasDerivAt_const_mul k).const_add 1).hasDerivWithinAt.congr_of_mem hpos hy
  rcases lt_trichotomy y 0 with h | h | h
  · exact (hl h.le).hasDerivAt (Iic_mem_nhds h)
  · exact ((hl h.le).union (hr h.ge)).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · exact (hr h.le).hasDerivAt (Ici_mem_nhds h)

private lemma mode_deriv (z : ℂ) (k x : ℝ) :
    HasDerivAt (mode z k) (k * mode (Complex.I * z) k x) x := by
  have he (c : ℂ) : mode c k = fun r => cos (k * r) * c.re - sin (k * r) * c.im := by
    funext r
    rw [mode, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hd : HasDerivAt (fun r => k * r) k x := hasDerivAt_const_mul k
  rw [he, he]
  apply ((hd.cos.mul_const z.re).sub (hd.sin.mul_const z.im)).congr_deriv
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-- The surface integrand with time multiplier `b` and `n` wavenumber factors. -/
private def coeff (A : 𝓢(ℝ, ℂ)) (n : ℕ) (b : ℝ → ℝ) (x k : ℝ) :=
  k ^ n * b k * mode (A k) k x

/-- Superpose the modes at height `y`. A horizontal derivative rotates `A` by `i` and
increments `n`; a vertical derivative just increments `n`. -/
private def profile (A : 𝓢(ℝ, ℂ)) (n : ℕ) (b : ℝ → ℝ) (x y : ℝ) :=
  ∫ k in Ioi (0 : ℝ), coeff A n b x k * exp (k * y)

private lemma coeff_bound (A : 𝓢(ℝ, ℂ)) (n : ℕ) {b : ℝ → ℝ} {C k : ℝ} (x : ℝ)
    (hb : |b k| ≤ C) : ‖coeff A n b x k‖ ≤ ‖k‖ ^ n * ‖A k‖ * C := by
  simp only [coeff, Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    _ = |k| ^ n * |mode (A k) k x| * |b k| := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (mode_bound _ _ _) (by positivity))
      hb (abs_nonneg _) (by positivity)

private lemma coeff_int (A : 𝓢(ℝ, ℂ)) (n : ℕ) {b : ℝ → ℝ} {C : ℝ}
    (hm : Measurable b) (hb : ∀ k > 0, |b k| ≤ C) (x : ℝ) :
    IntegrableOn (coeff A n b x) (Ioi 0) := by
  refine ((A.integrable_pow_mul volume n).mul_const C).integrableOn.mono'
    (by unfold coeff mode; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  exact coeff_bound A n x (hb k hk)

private lemma depth_bound {k y : ℝ} (hk : 0 < k) (hy : y ≤ 0) (a : ℝ) :
    ‖a * exp (k * y)‖ ≤ |a| := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
    hk.le hy))

private lemma attenuate {a : ℝ → ℝ} (ha : IntegrableOn a (Ioi 0)) {y : ℝ} (hy : y ≤ 0) :
    IntegrableOn (fun k => a k * exp (k * y)) (Ioi 0) := by
  exact ha.mul_bdd (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun k hk =>
    show ‖exp (k * y)‖ ≤ (1 : ℝ) by simpa using depth_bound hk hy 1)

private lemma profile_dx (A : 𝓢(ℝ, ℂ)) (n : ℕ) {b : ℝ → ℝ} {C : ℝ}
    (hm : Measurable b) (hb : ∀ k > 0, |b k| ≤ C) (x : ℝ) {y : ℝ} (hy : y ≤ 0) :
    HasDerivAt (fun r => profile A n b r y) (profile (Complex.I • A) (n + 1) b x y) x := by
  let D := Complex.I • A
  let major := fun k : ℝ => ‖k‖ ^ (n + 1) * ‖D k‖ * C
  have hi : IntegrableOn major (Ioi 0) :=
    ((D.integrable_pow_mul volume (n + 1)).mul_const C).integrableOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun r k =>
    coeff A n b r k * exp (k * y)) (F' := fun r k => coeff D (n + 1) b r k * exp (k * y))
    (s := univ) univ_mem (Eventually.of_forall fun r =>
      (attenuate (coeff_int A n hm hb r) hy).aestronglyMeasurable)
    (attenuate (coeff_int A n hm hb x) hy)
    (attenuate (coeff_int D (n + 1) hm hb x) hy).aestronglyMeasurable ?_ hi ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    intro r _
    refine (depth_bound hk hy _).trans ?_
    rw [← Real.norm_eq_abs]
    exact coeff_bound D (n + 1) r (hb k hk)
  · filter_upwards with k
    intro r _
    apply (((mode_deriv (A k) k r).const_mul (k ^ n * b k)).mul_const (exp (k * y))).congr_deriv
    change _ = k ^ (n + 1) * b k * mode (Complex.I * A k) k r * exp (k * y)
    ring

private lemma profile_dy (A : 𝓢(ℝ, ℂ)) (n : ℕ) {b : ℝ → ℝ} {C : ℝ}
    (hm : Measurable b) (hb : ∀ k > 0, |b k| ≤ C) (x : ℝ) {y : ℝ} (hy : y ≤ 0) :
    HasDerivWithinAt (profile A n b x) (profile A (n + 1) b x y) (Iic 0) y := by
  let a := coeff A n b x
  let d := coeff A (n + 1) b x
  have ha : IntegrableOn a (Ioi 0) := coeff_int A n hm hb x
  have hd : IntegrableOn d (Ioi 0) := coeff_int A (n + 1) hm hb x
  have hF : IntegrableOn (fun k => a k * depth k y) (Ioi 0) := by
    simpa only [depth, ite_eq_left hy] using attenuate ha hy
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r k => a k * depth k r) (F' := fun r k => d k * exp (k * min r 0))
    (s := univ) univ_mem (Eventually.of_forall fun r => ha.aestronglyMeasurable.mul
      (by by_cases hr : r ≤ 0 <;> simp only [depth, hr, ↓reduceIte] <;> fun_prop)) hF
    (attenuate hd (min_le_right y 0)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun k hk r _ =>
      depth_bound hk (min_le_right r 0) (d k)) hd.abs (Eventually.of_forall fun k r _ => by
        apply ((depth_deriv k r).const_mul (a k)).congr_deriv
        unfold a d coeff
        ring)
  rw [min_eq_left hy] at H
  apply H.2.hasDerivWithinAt.congr_of_mem _ hy
  intro r hr
  simp only [profile, a, depth, ite_eq_left (show r ≤ 0 from hr)]

private lemma profile_limit (A : 𝓢(ℝ, ℂ)) (n : ℕ) {b : ℝ → ℝ} {C : ℝ}
    (hm : Measurable b) (hb : ∀ k > 0, |b k| ≤ C) (x : ℝ) :
    Tendsto (profile A n b x) atBot (𝓝 0) := by
  have hi := coeff_int A n hm hb x
  have H := tendsto_integral_filter_of_dominated_convergence
    (F := fun y k => coeff A n b x k * exp (k * y)) (f := fun _ => (0 : ℝ))
    (l := atBot) (fun k => |coeff A n b x k|)
    ((eventually_le_atBot 0).mono fun _ hy => (attenuate hi hy).aestronglyMeasurable)
    ((eventually_le_atBot 0).mono fun _ hy => (ae_restrict_mem measurableSet_Ioi).mono
      fun _ hk => depth_bound hk hy _) hi.abs
    ((ae_restrict_mem measurableSet_Ioi).mono fun k hk => by
        simpa using (tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot
          (show 0 < k from hk))).const_mul (coeff A n b x k))
  rw [integral_zero] at H
  exact H

/-! ## C. Time derivatives -/

/-- The potential's time multiplier. Its value at zero wavenumber is never used. -/
private def pulse (g t k : ℝ) := sin (√(g * k) * t) / √(g * k)

private lemma pulse_bound {g k : ℝ} (hg : 0 < g) (t : ℝ) (hk : 0 < k) :
    |pulse g t k| ≤ |t| := by
  have hw : 0 < √(g * k) := by positivity
  rw [pulse, abs_div, abs_of_pos hw, div_le_iff₀ hw, mul_comm |t|]
  simpa only [abs_mul, abs_of_pos hw] using (abs_sin_le_abs (x := √(g * k) * t))

-- One time derivative may introduce one power of k. The remaining factor need only
-- be bounded on a time neighbourhood; this includes the sine quotient at low frequency.
private lemma profile_dt (A : 𝓢(ℝ, ℂ)) (x t : ℝ) (n : ℕ) {b d : ℝ → ℝ → ℝ} {C M : ℝ}
    (hm : ∀ r, Measurable (b r)) (hdm : Measurable (d t))
    (hb : ∀ k > 0, |b t k| ≤ C) (hd : ∀ r ∈ Metric.ball t 1, ∀ k > 0, |d r k| ≤ M)
    (h : ∀ k > 0, ∀ r, HasDerivAt (fun s => b s k) (k ^ n * d r k) r) :
    HasDerivAt (fun r => profile A 0 (b r) x 0) (profile A n (d t) x 0) t := by
  simp only [profile, mul_zero, exp_zero, mul_one]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r => coeff A 0 (b r) x) (F' := fun r => coeff A n (d r) x)
    (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun r => by have := hm r; unfold coeff mode; fun_prop)
    (coeff_int A 0 (hm t) hb x)
    (coeff_int A n hdm (hd t (Metric.mem_ball_self one_pos)) x).aestronglyMeasurable ?_
    (((A.integrable_pow_mul volume n).mul_const M).integrableOn (s := Ioi 0)) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    intro r hr
    exact coeff_bound A n x (hd r hr k hk)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    intro r _
    unfold coeff
    rw [pow_zero]
    simp only [one_mul]
    exact (h k hk r).mul_const _

private lemma surface_time (A : 𝓢(ℝ, ℂ)) {g : ℝ} (hg : 0 < g) (x t : ℝ) :
    let c := fun r k => cos (√(g * k) * r)
    HasDerivAt (fun r => profile A 0 (pulse g r) x 0) (profile A 0 (c t) x 0) t ∧
    HasDerivAt (fun r => profile A 0 (c r) x 0) (-g * profile A 1 (pulse g t) x 0) t := by
  intro c
  have hm (r : ℝ) : Measurable (pulse g r) := by unfold pulse; fun_prop
  have hc (r : ℝ) : Measurable (c r) := by unfold c; fun_prop
  constructor
  · refine profile_dt A x t 0 (d := c) hm (hc t) (fun k => pulse_bound hg t)
      (M := 1) (fun _ _ _ _ => abs_cos_le_one _) ?_
    intro k hk r
    have hw : 0 < √(g * k) := by positivity
    apply ((hasDerivAt_const_mul (x := r) (√(g * k))).sin.div_const (√(g * k))).congr_deriv
    simp [c, hw.ne']
  · let d := fun r k => -g * pulse g r k
    have hbound (r : ℝ) (hr : r ∈ Metric.ball t 1) (k : ℝ) (hk : 0 < k) :
        |d r k| ≤ g * (1 + |t|) := by
      rw [show d r k = -g * pulse g r k from rfl, abs_mul, abs_neg, abs_of_pos hg]
      refine mul_le_mul_of_nonneg_left ((pulse_bound hg r hk).trans ?_) hg.le
      rw [Metric.mem_ball, Real.dist_eq] at hr
      calc
        |r| = |r - t + t| := by ring_nf
        _ ≤ |r - t| + |t| := abs_add_le _ _
        _ ≤ 1 + |t| := by gcongr
    have hder (k : ℝ) (hk : 0 < k) (r : ℝ) :
        HasDerivAt (fun s => c s k) (k ^ 1 * d r k) r := by
      have hw : 0 < √(g * k) := by positivity
      apply (hasDerivAt_const_mul (x := r) (√(g * k))).cos.congr_deriv
      unfold d pulse
      field_simp
      rw [sq_sqrt (mul_pos hg hk).le]
    apply (profile_dt A x t 1 (b := c) (d := d) hc (measurable_const.mul (hm t))
      (C := 1) (fun _ _ => abs_cos_le_one _) hbound hder).congr_deriv
    unfold profile
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with k
    unfold coeff d
    ring

/-! ## D. The initial-value problem -/

private lemma twice_rotated (A : 𝓢(ℝ, ℂ)) (b : ℝ → ℝ) (x y : ℝ) :
    profile (Complex.I • Complex.I • A) 2 b x y = -profile A 2 b x y := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  unfold profile
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with k
  change k ^ 2 * b k * mode (-(A k)) k x * exp (k * y) = _
  simp only [mode, mul_neg, Complex.neg_re, coeff, neg_mul]

/-- **Cauchy–Poisson solution for an initial elevation in deep water.** Consider the linear
irrotational model about rest in an inviscid, incompressible liquid of constant positive
density below `y = 0`, with constant external pressure, no surface tension and downward
gravity `g > 0`. Use velocity `-∇φ`. For real Schwartz data `f`, horizontal position `x` and
angular wavenumber `k > 0`, set

$$
\omega(k)=\sqrt{gk}, \qquad B(k,x)=\int_{\mathbb R} f(s)\cos(k(x-s))\,ds.
$$

At time `t ≥ 0` the elevation and potential are

$$
\begin{aligned}
\eta(x,t)&=\pi^{-1}\int_0^\infty B(k,x)\cos(\omega(k)t)\,dk, \\
\phi(x,y,t)&=\frac{g}{\pi}\int_0^\infty B(k,x)e^{ky}
  \frac{\sin(\omega(k)t)}{\omega(k)}\,dk.
\end{aligned}
$$

The potential is harmonic for `y < 0`. At fixed `x,t` both velocity components tend to zero
as `y` tends to minus infinity. At `y = 0` the surface conditions are `φₜ = gη` and `ηₜ = -φᵧ`.
Initially `η(x,0) = f(x)` and `φ(x,y,0) = 0` throughout `y ≤ 0`. Derivatives are classical,
from the liquid side for height and from nonnegative times at the initial instant.

The integrals use Lebesgue measure. Lean returns zero for nonintegrable integrands, absent
derivatives, negative real square-root arguments and division by zero. The wavenumber range
excludes zero; Schwartz decay and the bound `|sin(ωt)/ω| ≤ |t|` ensure convergence here.

The Schwartz hypothesis specifies the initial data. The pointwise justification for this
class, including decay of the integrated velocity field at depth, is derived here.

Source: [H. Lamb, *Hydrodynamics* (6th ed., deep-water modes: Art. 227 (1)–(6), pp. 363–364;
Art. 228 (10), (12)–(13), p. 365; Fourier superposition: Art. 238 (1)–(7),
p. 384)][lamb1932hydrodynamics] (not read; unverified). -/
theorem cauchyPoisson_initialElevation (f : 𝓢(ℝ, ℝ)) {g : ℝ} (hg : 0 < g) (x t : ℝ)
    (ht : 0 ≤ t) :
    let ω := fun k => √(g * k)
    let B := fun k x => ∫ s : ℝ, f s * cos (k * (x - s))
    let η := fun x t => (1 / π) * ∫ k in Ioi (0 : ℝ), B k x * cos (ω k * t)
    let φ := fun x y t => (g / π) * ∫ k in Ioi (0 : ℝ), B k x * exp (k * y) * (sin (ω k * t) / ω k)
    let dx := fun x y => deriv (fun r => φ r y t) x
    let dy := fun x y => derivWithin (fun r => φ x r t) (Iic 0) y
    (∀ y ≤ 0, DifferentiableAt ℝ (fun r => φ r y t) x ∧
      DifferentiableWithinAt ℝ (fun r => φ x r t) (Iic 0) y) ∧
    (∀ y < 0, DifferentiableAt ℝ (fun r => dx r y) x ∧ DifferentiableAt ℝ (dy x) y ∧
      deriv (fun r => dx r y) x + deriv (dy x) y = 0) ∧
    Tendsto (fun y => (dx x y, dy x y)) atBot (𝓝 (0, 0)) ∧
    HasDerivWithinAt (φ x 0) (g * η x t) (Ici 0) t ∧
    HasDerivWithinAt (η x) (-dy x 0) (Ici 0) t ∧
    η x 0 = f x ∧ ∀ y ≤ 0, φ x y 0 = 0 := by
  intro ω B η φ dx dy
  let A := spectrum f
  let c := fun t k => cos (ω k * t)
  have hη : η = fun u s => (1 / π) * profile A 0 (c s) u 0 := by
    funext u s
    simp only [η, profile, coeff, B, c, A, cosine_mode, pow_zero, one_mul, mul_zero,
      exp_zero, mul_one, mul_comm (cos _)]
  have hφ : φ = fun u y s => (g / π) * profile A 0 (pulse g s) u y := by
    funext u y s
    unfold φ profile
    congr 1
    apply integral_congr_ae
    filter_upwards with k
    unfold B coeff pulse ω A
    rw [cosine_mode]
    ring
  have hm : Measurable (pulse g t) := by unfold pulse; fun_prop
  have hb (k : ℝ) (hk : 0 < k) : |pulse g t k| ≤ t :=
    (pulse_bound hg t hk).trans_eq (abs_of_nonneg ht)
  have hx (u y : ℝ) (hy : y ≤ 0) : dx u y = (g / π) *
      profile (Complex.I • A) 1 (pulse g t) u y := by
    unfold dx
    rw [hφ]
    exact ((profile_dx A 0 hm hb u hy).const_mul (g / π)).deriv
  have hv (u y : ℝ) (hy : y ≤ 0) : dy u y = (g / π) * profile A 1 (pulse g t) u y := by
    unfold dy
    rw [hφ]
    exact ((profile_dy A 0 hm hb u hy).const_mul (g / π)).derivWithin
      (uniqueDiffOn_Iic 0 y hy)
  obtain ⟨htφ, htη⟩ := surface_time A hg x t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [hφ]
    exact ⟨((profile_dx A 0 hm hb x hy).const_mul (g / π)).differentiableAt,
      ((profile_dy A 0 hm hb x hy).const_mul (g / π)).differentiableWithinAt⟩
  · intro y hy
    have hxx : HasDerivAt (fun r => dx r y)
        (g / π * -profile A 2 (pulse g t) x y) x := by
      rw [← twice_rotated]
      exact ((profile_dx (Complex.I • A) 1 hm hb x hy.le).const_mul (g / π)).congr_of_eventuallyEq
        (Eventually.of_forall fun r => hx r y hy.le)
    have hyy : HasDerivAt (dy x) (g / π * profile A 2 (pulse g t) x y) y := by
      refine (((profile_dy A 1 hm hb x hy.le).hasDerivAt (Iic_mem_nhds hy)).const_mul
        (g / π)).congr_of_eventuallyEq ?_
      exact (eventually_mem_set.mpr (Iic_mem_nhds hy)).mono fun r hr => hv x r hr
    refine ⟨hxx.differentiableAt, hyy.differentiableAt, ?_⟩
    rw [hxx.deriv, hyy.deriv]
    ring
  · have l₁ := (profile_limit (Complex.I • A) 1 hm hb x).const_mul (g / π)
    have l₂ := (profile_limit A 1 hm hb x).const_mul (g / π)
    rw [mul_zero] at l₁ l₂
    refine (l₁.prodMk_nhds l₂).congr' ?_
    filter_upwards [eventually_le_atBot 0] with y hy
    exact Prod.ext (hx x y hy).symm (hv x y hy).symm
  · rw [hφ, hη]
    apply ((htφ.const_mul (g / π)).congr_deriv _).hasDerivWithinAt
    unfold c ω
    ring
  · rw [hv x 0 le_rfl, hη]
    apply ((htη.const_mul (1 / π)).congr_deriv _).hasDerivWithinAt
    ring
  · rw [hη]
    simpa only [profile, coeff, c, mul_zero, cos_zero, exp_zero, pow_zero, one_mul, mul_one]
      using cosine_inversion f x
  · intro y _
    simp [φ]

end

end FluidDynamics
