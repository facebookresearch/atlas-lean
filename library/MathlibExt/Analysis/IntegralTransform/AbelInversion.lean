/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Recovering a radial profile from its projection

Let `ρ : ℝ → ℝ` be the radial profile of a spherically symmetric density `x ↦ ρ ‖x‖` in space. Its
integral along a line at distance `R > 0` from the centre is
$\Sigma(R) = \int_{-\infty}^{\infty} \rho\bigl(\sqrt{R^2 + z^2}\bigr)\,dz$, which by Mathlib's
convention is `0` when the integrand is not integrable. This file shows how to recover `ρ` on
`(0, ∞)` from `Σ`: if `ρ` is continuously differentiable on `(0, ∞)` and has compact support,
then `Σ` is differentiable on `(0, ∞)` and, for every `r > 0`,
$$\rho(r) = -\frac{1}{\pi} \int_r^\infty \frac{\Sigma'(R)}{\sqrt{R^2 - r^2}}\,dR,$$
where the integral converges absolutely. The function `Σ` is known as the Abel transform of `ρ`, and
the formula as Abel inversion.

The file also evaluates the integral
$\int_r^s \frac{R\,dR}{\sqrt{(R^2 - r^2)(s^2 - R^2)}} = \frac{\pi}{2}$ for `0 ≤ r < s`, which is
improper at both ends when `0 < r`.

## Main definitions

* `MetaMathlibExt.abelTransform`: the function `Σ` attached to a profile `ρ`.

## Main results

* `MetaMathlibExt.integral_abelKernel`: for `0 ≤ r < s`, the value `π / 2` of the kernel integral;
  for `0 ≤ r`, the integrand is integrable on `(r, s)` by `MetaMathlibExt.integrableOn_abelKernel`.
* `MetaMathlibExt.abelTransform_eq_integral_Ioi`: for `R > 0` and every profile `ρ`, `Σ(R)` as an
  integral over `(R, ∞)`, with Mathlib's convention that a nonintegrable integrand has integral
  `0`.
* `MetaMathlibExt.hasDerivAt_abelTransform`: if `ρ` is continuously differentiable on `(0, ∞)` and
  has compact support, the derivative of `Σ` at a point `R > 0`.
* `MetaMathlibExt.abelTransform_inversion`: under the same hypotheses on `ρ`, the inversion formula
  at every `r > 0`; the integrand is integrable on `(r, ∞)` by
  `MetaMathlibExt.integrableOn_deriv_abelTransform_div`.

## Implementation notes

The differentiation and inversion results assume that `ρ` is continuously differentiable at every
positive point and has compact support in `ℝ`. The support `tsupport ρ` may contain `0`, and `ρ`
need not have a limit or any regularity at `0`: for a fixed positive evaluation radius, the
arguments at which the proofs evaluate `ρ` and its derivative stay bounded away from `0`. In
particular the results apply when `ρ` is continuously differentiable on `ℝ` with compact support
contained in `(0, ∞)`.

The proof of the inversion formula does not use the kernel identity. The substitution
`R = √(r ^ 2 + w ^ 2)` removes the singularity at `R = r` and turns the integral over `(r, ∞)` into
the integral over a half-plane of a continuous function of the distance to the origin with compact
support. Polar coordinates then reduce it to `π` times the integral of `ρ'` over `(r, ∞)`.

The module `Domains.EarthScience.HerglotzWiechert` contains the kernel identity for `0 < r < s`, in
the form `∫ R in r..s, 2 * R / √(s ^ 2 - R ^ 2) / √(R ^ 2 - r ^ 2) = π`, as its private lemma
`abel_kernel`, used in its Herglotz–Wiechert inversion.
-/

@[expose] public section

open MeasureTheory Set Filter Real

namespace MetaMathlibExt

variable {ρ : ℝ → ℝ} {r s R : ℝ}

/-! ### The kernel identity -/

private lemma hasDerivAt_arcsin_sqrt (hr : 0 ≤ r) (hR : R ∈ Ioo r s) :
    HasDerivAt (fun x ↦ arcsin √((x ^ 2 - r ^ 2) / (s ^ 2 - r ^ 2)))
      (R / √((R ^ 2 - r ^ 2) * (s ^ 2 - R ^ 2))) R := by
  obtain ⟨h1, h2⟩ := hR
  have hp : 0 < R ^ 2 - r ^ 2 := by nlinarith
  have hq : 0 < s ^ 2 - R ^ 2 := by nlinarith
  have hd : 0 < s ^ 2 - r ^ 2 := by linarith
  have hdiv : 0 < (R ^ 2 - r ^ 2) / (s ^ 2 - r ^ 2) := div_pos hp hd
  have hlt : (R ^ 2 - r ^ 2) / (s ^ 2 - r ^ 2) < 1 := by rw [div_lt_one hd]; linarith
  have hsqrt : √((R ^ 2 - r ^ 2) / (s ^ 2 - r ^ 2)) < 1 := by
    rw [sqrt_lt' one_pos]; simpa using hlt
  have h3 : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - r ^ 2) / (s ^ 2 - r ^ 2))
      (2 * R / (s ^ 2 - r ^ 2)) R := by
    simpa using ((hasDerivAt_pow 2 R).sub_const (r ^ 2)).div_const (s ^ 2 - r ^ 2)
  have h4 := (hasDerivAt_arcsin (by linarith [sqrt_nonneg ((R ^ 2 - r ^ 2) / (s ^ 2 - r ^ 2))])
    hsqrt.ne).comp R (h3.sqrt hdiv.ne')
  refine h4.congr_deriv ?_
  have h5 : 1 - √((R ^ 2 - r ^ 2) / (s ^ 2 - r ^ 2)) ^ 2 = (s ^ 2 - R ^ 2) / (s ^ 2 - r ^ 2) := by
    rw [sq_sqrt hdiv.le]; field_simp; ring
  rw [h5, sqrt_div hp.le, sqrt_div hq.le, sqrt_mul hp.le]
  have := sqrt_pos.2 hp
  have := sqrt_pos.2 hq
  have := sqrt_pos.2 hd
  field_simp
  rw [sq_sqrt hd.le]

private lemma continuousOn_arcsin_sqrt :
    ContinuousOn (fun x ↦ arcsin √((x ^ 2 - r ^ 2) / (s ^ 2 - r ^ 2))) (Icc r s) :=
  (continuous_arcsin.comp (by fun_prop)).continuousOn

/-- For `0 ≤ r`, the function `R ↦ R / √((R ^ 2 - r ^ 2) * (s ^ 2 - R ^ 2))` is integrable on
`(r, s)`. -/
lemma integrableOn_abelKernel (hr : 0 ≤ r) :
    IntegrableOn (fun R ↦ R / √((R ^ 2 - r ^ 2) * (s ^ 2 - R ^ 2))) (Ioo r s) :=
  (intervalIntegral.integrableOn_deriv_of_nonneg continuousOn_arcsin_sqrt
    (fun _ hR ↦ hasDerivAt_arcsin_sqrt hr hR)
    fun _ hR ↦ div_nonneg (hr.trans hR.1.le) (sqrt_nonneg _)).mono_set Ioo_subset_Ioc_self

/-- **Kernel identity.** For `0 ≤ r < s`, the integral of
`R / √((R ^ 2 - r ^ 2) * (s ^ 2 - R ^ 2))` over `R ∈ (r, s)` equals `π / 2`. -/
theorem integral_abelKernel (hr : 0 ≤ r) (hrs : r < s) :
    ∫ R in Ioo r s, R / √((R ^ 2 - r ^ 2) * (s ^ 2 - R ^ 2)) = π / 2 := by
  have hd : s ^ 2 - r ^ 2 ≠ 0 := by nlinarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hrs.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrs.le continuousOn_arcsin_sqrt
      (fun _ hR ↦ hasDerivAt_arcsin_sqrt hr hR)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hrs.le).2 (integrableOn_abelKernel hr))]
  simp [div_self hd]

/-! ### The Abel transform -/

/-- The projection `Σ(R) = ∫ z, ρ √(R ^ 2 + z ^ 2)`, over all real `z`, of a radial profile `ρ`: the
integral of the spherically symmetric function with profile `ρ` along a line at distance `|R|` from
the centre. By Mathlib's convention for the Bochner integral, the value is `0` when the integrand
is not integrable. -/
noncomputable def abelTransform (ρ : ℝ → ℝ) (R : ℝ) : ℝ :=
  ∫ z, ρ √(R ^ 2 + z ^ 2)

private lemma sqrt_sq_add_sq_pos (hR : 0 < R) (z : ℝ) : 0 < √(R ^ 2 + z ^ 2) := by positivity

private lemma image_sqrt_sq_add_sq (hr : 0 < r) :
    (fun w ↦ √(r ^ 2 + w ^ 2)) '' Ioi 0 = Ioi r := by
  ext x
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact lt_sqrt_of_sq_lt (by nlinarith)
  · intro hx
    refine ⟨√(x ^ 2 - r ^ 2), sqrt_pos.2 (by nlinarith), ?_⟩
    rw [sq_sqrt (by nlinarith), add_sub_cancel, sqrt_sq (by linarith)]

private lemma injOn_sqrt_sq_add_sq : InjOn (fun w ↦ √(r ^ 2 + w ^ 2)) (Ioi 0) := by
  intro x hx y hy hxy
  have h := (sqrt_inj (by positivity) (by positivity)).1 hxy
  exact (sq_eq_sq₀ (le_of_lt hx) (le_of_lt hy)).1 (by linarith)

private lemma hasDerivAt_sqrt_sq_add_sq (hr : 0 < r) (w : ℝ) :
    HasDerivAt (fun w ↦ √(r ^ 2 + w ^ 2)) (w / √(r ^ 2 + w ^ 2)) w := by
  have h := ((hasDerivAt_pow 2 w).const_add (r ^ 2)).sqrt (by positivity)
  refine h.congr_deriv ?_
  have := sqrt_sq_add_sq_pos hr w
  field_simp
  simp

private lemma abs_deriv_smul_eq {g : ℝ → ℝ} {w : ℝ} (hw : w ∈ Ioi 0) :
    |w / √(r ^ 2 + w ^ 2)| • g √(r ^ 2 + w ^ 2) = w / √(r ^ 2 + w ^ 2) * g √(r ^ 2 + w ^ 2) := by
  rw [abs_of_nonneg (div_nonneg (le_of_lt hw) (sqrt_nonneg _)), smul_eq_mul]

/-- For `r > 0`, the substitution `R = √(r ^ 2 + w ^ 2)` for integrability: `g` is integrable on
`(r, ∞)` if and only if `w ↦ w / √(r ^ 2 + w ^ 2) * g √(r ^ 2 + w ^ 2)` is integrable on
`(0, ∞)`. -/
private lemma integrableOn_Ioi_iff_sqrt (hr : 0 < r) (g : ℝ → ℝ) :
    IntegrableOn g (Ioi r) ↔
      IntegrableOn (fun w ↦ w / √(r ^ 2 + w ^ 2) * g √(r ^ 2 + w ^ 2)) (Ioi 0) := by
  rw [← image_sqrt_sq_add_sq hr, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi (fun w _ ↦ (hasDerivAt_sqrt_sq_add_sq hr w).hasDerivWithinAt)
    injOn_sqrt_sq_add_sq]
  exact integrableOn_congr_fun (fun w hw ↦ abs_deriv_smul_eq hw) measurableSet_Ioi

/-- For `r > 0`, the substitution `R = √(r ^ 2 + w ^ 2)` in an integral over `(r, ∞)`. -/
private lemma integral_Ioi_eq_sqrt (hr : 0 < r) (g : ℝ → ℝ) :
    ∫ x in Ioi r, g x = ∫ w in Ioi 0, w / √(r ^ 2 + w ^ 2) * g √(r ^ 2 + w ^ 2) := by
  rw [← image_sqrt_sq_add_sq hr, integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi (fun w _ ↦ (hasDerivAt_sqrt_sq_add_sq hr w).hasDerivWithinAt)
    injOn_sqrt_sq_add_sq]
  exact setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ abs_deriv_smul_eq hw

/-- For `R > 0`, the projection of any profile `ρ` is `2 ∫ ρ(u) u / √(u ^ 2 - R ^ 2) du` over
`u ∈ (R, ∞)`. No regularity of `ρ` is assumed: with Mathlib's convention that the integral of a
nonintegrable function is `0`, the identity holds for every `ρ`. -/
lemma abelTransform_eq_integral_Ioi (ρ : ℝ → ℝ) (hR : 0 < R) :
    abelTransform ρ R = 2 * ∫ u in Ioi R, ρ u * (u / √(u ^ 2 - R ^ 2)) := by
  have h := integral_comp_abs (f := fun z ↦ ρ √(R ^ 2 + z ^ 2))
  simp only [sq_abs] at h
  rw [abelTransform, h, integral_Ioi_eq_sqrt hR]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_
  have := sqrt_sq_add_sq_pos hR w
  rw [sq_sqrt (by positivity), add_sub_cancel_left, sqrt_sq hw.le]
  field_simp

/-! ### Differentiating the transform -/

private lemma exists_eq_zero_of_lt (hc : HasCompactSupport ρ) :
    ∃ M, ∀ x, M < x → ρ x = 0 ∧ deriv ρ x = 0 := by
  obtain ⟨M, hM⟩ := hc.isBounded.subset_closedBall 0
  refine ⟨M, fun x hx ↦ ?_⟩
  have h : x ∉ tsupport ρ := fun h ↦ by
    have := hM h
    rw [mem_closedBall_zero_iff, norm_eq_abs] at this
    linarith [le_abs_self x]
  exact ⟨image_eq_zero_of_notMem_tsupport h,
    by_contra fun h' ↦ h (support_deriv_subset h')⟩

private lemma lt_sqrt_of_lt_abs {M a z : ℝ} (hz : M < |z|) : M < √(a ^ 2 + z ^ 2) :=
  hz.trans_le (abs_le_sqrt (by nlinarith [sq_nonneg a]))

private lemma continuous_comp_sqrt {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ioi 0)) (hR : 0 < R) :
    Continuous fun z ↦ φ √(R ^ 2 + z ^ 2) :=
  hφ.comp_continuous (by fun_prop) fun z ↦ sqrt_sq_add_sq_pos hR z

private lemma continuousOn_deriv (hρ : ContDiffOn ℝ 1 ρ (Ioi 0)) :
    ContinuousOn (deriv ρ) (Ioi 0) :=
  hρ.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl

private lemma hasDerivAt_of_pos (hρ : ContDiffOn ℝ 1 ρ (Ioi 0)) {u : ℝ} (hu : 0 < u) :
    HasDerivAt ρ (deriv ρ u) u :=
  ((hρ.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds hu)).hasDerivAt

/-- If `ρ` is continuously differentiable on `(0, ∞)` and has compact support, then for `R > 0` its
projection `Σ` has at `R` the derivative
`∫ z, ρ' √(R ^ 2 + z ^ 2) * (R / √(R ^ 2 + z ^ 2))`, over all real `z`. -/
theorem hasDerivAt_abelTransform (hρ : ContDiffOn ℝ 1 ρ (Ioi 0)) (hc : HasCompactSupport ρ)
    (hR : 0 < R) :
    HasDerivAt (abelTransform ρ)
      (∫ z, deriv ρ √(R ^ 2 + z ^ 2) * (R / √(R ^ 2 + z ^ 2))) R := by
  obtain ⟨M, hM⟩ := exists_eq_zero_of_lt hc
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := R / 2) (b := M)).exists_bound_of_continuousOn
    ((continuousOn_deriv hρ).mono fun x hx ↦ (half_pos hR).trans_le hx.1)
  have hF (x : ℝ) (hx : 0 < x) : Continuous fun z ↦ ρ √(x ^ 2 + z ^ 2) :=
    continuous_comp_sqrt hρ.continuousOn hx
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioi (R / 2))
    (F := fun x z ↦ ρ √(x ^ 2 + z ^ 2))
    (F' := fun x z ↦ deriv ρ √(x ^ 2 + z ^ 2) * (x / √(x ^ 2 + z ^ 2)))
    (bound := (Icc (-M) M).indicator fun _ ↦ max C 0)
    (Ioi_mem_nhds (half_lt_self hR)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [Ioi_mem_nhds hR] with x hx using (hF x hx).aestronglyMeasurable
  · refine (hF R hR).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := -M) (b := M)) fun z hz ↦ ?_)
    exact (hM _ (lt_sqrt_of_lt_abs (not_le.1 fun h ↦ hz (abs_le.1 h)))).1
  · exact ((continuous_comp_sqrt (continuousOn_deriv hρ) hR).mul
      (continuous_const.div (by fun_prop) fun z ↦
        (sqrt_sq_add_sq_pos hR z).ne')).aestronglyMeasurable
  · refine .of_forall fun z x (hx : R / 2 < x) ↦ ?_
    have hx0 : 0 < x := (half_pos hR).trans hx
    by_cases hz : z ∈ Icc (-M) M
    · rw [indicator_of_mem hz, norm_mul]
      have h1 : x ≤ √(x ^ 2 + z ^ 2) := le_sqrt_of_sq_le (by nlinarith [sq_nonneg z])
      have h2 : ‖x / √(x ^ 2 + z ^ 2)‖ ≤ 1 := by
        rw [norm_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ h1 (sqrt_nonneg _)
      have h3 : ‖deriv ρ √(x ^ 2 + z ^ 2)‖ ≤ max C 0 := by
        by_cases h : √(x ^ 2 + z ^ 2) ≤ M
        · exact (hC _ ⟨hx.le.trans h1, h⟩).trans (le_max_left _ _)
        · rw [(hM _ (not_le.1 h)).2, norm_zero]
          exact le_max_right _ _
      exact (mul_le_mul h3 h2 (norm_nonneg _) (le_max_right _ _)).trans_eq (mul_one _)
    · rw [indicator_of_notMem hz,
        (hM _ (lt_sqrt_of_lt_abs (not_le.1 fun h ↦ hz (abs_le.1 h)))).2, zero_mul, norm_zero]
  · exact (integrable_indicator_iff measurableSet_Icc).2 (by simp)
  · refine .of_forall fun z x (hx : R / 2 < x) ↦ ?_
    have hx0 : 0 < x := (half_pos hR).trans hx
    have h1 := ((hasDerivAt_pow 2 x).add_const (z ^ 2)).sqrt (by positivity)
    have h2 := (hasDerivAt_of_pos hρ (sqrt_sq_add_sq_pos hx0 z)).comp x h1
    refine h2.congr_deriv ?_
    have := sqrt_sq_add_sq_pos hx0 z
    field_simp
    push_cast
    ring

/-- If `ρ` is continuously differentiable on `(0, ∞)` and has compact support, then its projection
is differentiable on `(0, ∞)`. -/
lemma differentiableOn_abelTransform (hρ : ContDiffOn ℝ 1 ρ (Ioi 0)) (hc : HasCompactSupport ρ) :
    DifferentiableOn ℝ (abelTransform ρ) (Ioi 0) := fun _ hR ↦
  (hasDerivAt_abelTransform hρ hc hR).differentiableAt.differentiableWithinAt

/-! ### The inversion formula -/

/-- If `ρ` is continuously differentiable on `(0, ∞)` and has compact support, and `r > 0`, then
`R ↦ Σ'(R) / √(R ^ 2 - r ^ 2)` is integrable on `(r, ∞)` and its integral there is `-(π * ρ r)`:
the integrability and the value in the inversion formula, proved together. -/
private lemma integrable_and_integral (hρ : ContDiffOn ℝ 1 ρ (Ioi 0)) (hc : HasCompactSupport ρ)
    (hr : 0 < r) :
    IntegrableOn (fun R ↦ deriv (abelTransform ρ) R / √(R ^ 2 - r ^ 2)) (Ioi r) ∧
      ∫ R in Ioi r, deriv (abelTransform ρ) R / √(R ^ 2 - r ^ 2) = -(π * ρ r) := by
  obtain ⟨M, hM⟩ := exists_eq_zero_of_lt hc
  -- the common integrand after both substitutions, as a function of the squared radius
  let h : ℝ → ℝ := fun v ↦ deriv ρ √(r ^ 2 + v) / √(r ^ 2 + v)
  have hcont : Continuous fun p : ℝ × ℝ ↦ h (p.1 ^ 2 + p.2 ^ 2) := by
    have hpos (p : ℝ × ℝ) : 0 < √(r ^ 2 + (p.1 ^ 2 + p.2 ^ 2)) := by positivity
    exact ((continuousOn_deriv hρ).comp_continuous (by fun_prop) hpos).div (by fun_prop)
      fun p ↦ (hpos p).ne'
  have hint : Integrable fun p : ℝ × ℝ ↦ h (p.1 ^ 2 + p.2 ^ 2) := by
    refine hcont.integrable_of_hasCompactSupport (HasCompactSupport.intro
      ((isCompact_Icc (a := -M) (b := M)).prod (isCompact_Icc (a := -M) (b := M))) fun p hp ↦ ?_)
    have h1 : M < √(r ^ 2 + (p.1 ^ 2 + p.2 ^ 2)) := by
      by_contra! h2
      refine hp ⟨abs_le.1 (le_trans (abs_le_sqrt ?_) h2), abs_le.1 (le_trans (abs_le_sqrt ?_) h2)⟩
      · nlinarith [sq_nonneg r, sq_nonneg p.2]
      · nlinarith [sq_nonneg r, sq_nonneg p.1]
    simp only [h, (hM _ h1).2, zero_div]
  -- the integrand in the variable `w = √(R ^ 2 - r ^ 2)`
  have hcongr : ∀ w ∈ Ioi (0 : ℝ), w / √(r ^ 2 + w ^ 2) *
      (deriv (abelTransform ρ) √(r ^ 2 + w ^ 2) / √(√(r ^ 2 + w ^ 2) ^ 2 - r ^ 2)) =
        ∫ z, h (w ^ 2 + z ^ 2) := by
    intro w (hw : 0 < w)
    have hR := sqrt_sq_add_sq_pos hr w
    rw [(hasDerivAt_abelTransform hρ hc hR).deriv, sq_sqrt (by positivity), add_sub_cancel_left,
      sqrt_sq hw.le, div_mul_div_comm, mul_comm w, mul_div_mul_right _ _ hw.ne',
      ← integral_div]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [h, add_assoc]
    field_simp
  have hint' : Integrable fun w ↦ ∫ z, h (w ^ 2 + z ^ 2) := hint.integral_prod_left
  refine ⟨(integrableOn_Ioi_iff_sqrt hr _).2
    (hint'.integrableOn.congr_fun (fun w hw ↦ (hcongr w hw).symm) measurableSet_Ioi), ?_⟩
  rw [integral_Ioi_eq_sqrt hr, setIntegral_congr_fun measurableSet_Ioi hcongr]
  have h1 := integral_comp_abs (f := fun w ↦ ∫ z, h (w ^ 2 + z ^ 2))
  simp only [sq_abs] at h1
  have h2 : ∫ w, ∫ z, h (w ^ 2 + z ^ 2) = 2 * π * ∫ t in Ioi 0, t * h (t ^ 2) := by
    rw [← integral_prod _ hint, ← Measure.volume_eq_prod, ← integral_comp_polarCoord_symm]
    have h3 (p : ℝ × ℝ) : p.1 • h ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) =
        p.1 * h (p.1 ^ 2) * 1 := by
      simp only [polarCoord_symm_apply, smul_eq_mul, mul_one]
      congr 2
      linear_combination p.1 ^ 2 * cos_sq_add_sin_sq p.2
    simp_rw [h3]
    rw [polarCoord_target, Measure.volume_eq_prod,
      setIntegral_prod_mul (fun t ↦ t * h (t ^ 2)) fun _ ↦ 1]
    simp [pi_pos.le]
    ring
  have h4 : ∫ t in Ioi 0, t * h (t ^ 2) = -ρ r := by
    have h5 : ∫ u in Ioi r, deriv ρ u = 0 - ρ r := by
      refine integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun x hx ↦ hasDerivAt_of_pos hρ (hr.trans_le hx)) ?_ ?_
      · have h6 : IntegrableOn (deriv ρ) (Icc r M) :=
          ((continuousOn_deriv hρ).mono fun x (hx : x ∈ Icc r M) ↦
            hr.trans_le hx.1).integrableOn_Icc
        exact .of_inter_support measurableSet_Ioi
          (h6.mono_set fun x (hx : x ∈ Ioi r ∩ Function.support (deriv ρ)) ↦
            ⟨le_of_lt hx.1, not_lt.1 fun hxM ↦ hx.2 (hM x hxM).2⟩)
      · exact tendsto_const_nhds.congr' ((eventually_gt_atTop M).mono fun x hx ↦ (hM x hx).1.symm)
    rw [← zero_sub, ← h5, integral_Ioi_eq_sqrt hr]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [h]
    ring
  rw [h4] at h2
  linarith

/-- If `ρ` is continuously differentiable on `(0, ∞)` and has compact support, with projection `Σ`,
then for `r > 0` the function `R ↦ Σ'(R) / √(R ^ 2 - r ^ 2)` is integrable on `(r, ∞)`. -/
theorem integrableOn_deriv_abelTransform_div (hρ : ContDiffOn ℝ 1 ρ (Ioi 0))
    (hc : HasCompactSupport ρ) (hr : 0 < r) :
    IntegrableOn (fun R ↦ deriv (abelTransform ρ) R / √(R ^ 2 - r ^ 2)) (Ioi r) :=
  (integrable_and_integral hρ hc hr).1

/-- **Inversion of the projection.** Let `ρ` be continuously differentiable on `(0, ∞)` with
compact support, and let `Σ = abelTransform ρ` be its projection. Then for every `r > 0`, the value
`ρ r` is `-(1 / π)` times the integral of `Σ'(R) / √(R ^ 2 - r ^ 2)` over `R ∈ (r, ∞)`. -/
theorem abelTransform_inversion (hρ : ContDiffOn ℝ 1 ρ (Ioi 0)) (hc : HasCompactSupport ρ)
    (hr : 0 < r) :
    ρ r = -(1 / π) * ∫ R in Ioi r, deriv (abelTransform ρ) R / √(R ^ 2 - r ^ 2) := by
  rw [(integrable_and_integral hρ hc hr).2]
  field_simp

end MetaMathlibExt
