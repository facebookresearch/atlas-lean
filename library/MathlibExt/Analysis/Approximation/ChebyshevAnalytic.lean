/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import MathlibExt.Analysis.Approximation.ChebyshevSeries

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Chebyshev coefficients of analytic functions

If `f` is analytic in the open Bernstein ellipse `E_ρ`, `ρ > 1`, with `|f| ≤ M` there, then its
Chebyshev coefficients satisfy `|a_0| ≤ M` and `|a_k| ≤ 2 M ρ^{-k}` for every `k`
(`norm_chebCoeff_le_of_analytic`). Theorem 8.1 of L. N. Trefethen, *Approximation Theory and
Approximation Practice*, states the second bound for `k ≥ 1`, a special case; at `k = 0` it
follows from `|a_0| ≤ M`.

The bound on `a_0` holds because `|f| ≤ M` on `[-1, 1]`. For `k ≥ 1` the proof follows
Trefethen's. The Joukowski map `w ↦ (w + w⁻¹) / 2` sends `e^{iθ}` to `cos θ` and the circle
`|w| = s` to the ellipse `|z - 1| + |z + 1| = s + s⁻¹`, so it maps the annulus `ρ⁻¹ < |w| < ρ`,
and in particular `1 ≤ |w| < ρ`, into `E_ρ`. This writes `a_k` as `(π i)⁻¹` times the integral
of `f((w + w⁻¹) / 2) w^{-k-1}` over the unit circle. Cauchy's theorem for an annulus moves the
contour to the circle `|w| = s`, `1 < s < ρ`, where the integral is at most `2 π M s^{-k}`, and
letting `s → ρ` gives the bound.

Under the same hypotheses, for every `n : ℕ` the error of the degree-`n` Chebyshev projection is
at most `2 M ρ^{-n} / (ρ - 1)` on `[-1, 1]`. The bound is the sum of the geometric majorant for
terms beyond degree `n`. For every `n : ℕ` the error of the degree-`n` Chebyshev interpolant is
at most `4 M ρ^{-n} / (ρ - 1)` on `[-1, 1]`: by aliasing at the Chebyshev points it is at most
twice the same tail (`norm_sub_chebInterp_le_of_lipschitz`). Trefethen's Theorem 8.2 states this
for `n ≥ 1`, a special case.

## References

* Lloyd N. Trefethen, *Approximation Theory and Approximation Practice*, extended edition,
  SIAM, 2019, p. 57, Theorems 8.1 and 8.2 (projection bound (8.2) and interpolation bound).
  https://doi.org/10.1137/1.9781611975949.ch8
-/

open Filter Metric Set Topology
open scoped Real NNReal
open Polynomial

namespace MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted

/-- The Joukowski image of `w ≠ 0` has focal distance sum `|w| + |w|⁻¹`. -/
private theorem joukowski_norm_sum {w : ℂ} (hw : w ≠ 0) :
    ‖(w + w⁻¹) / 2 - 1‖ + ‖(w + w⁻¹) / 2 + 1‖ = ‖w‖ + ‖w‖⁻¹ := by
  have h₁ : (w + w⁻¹) / 2 - 1 = (w - 1) ^ 2 / (2 * w) := by field_simp; ring
  have h₂ : (w + w⁻¹) / 2 + 1 = (w + 1) ^ 2 / (2 * w) := by field_simp; ring
  have hpar : ‖w - 1‖ ^ 2 + ‖w + 1‖ ^ 2 = 2 * (‖w‖ ^ 2 + 1) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.add_re,
      Complex.sub_im, Complex.add_im, Complex.one_re, Complex.one_im]
    ring
  have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [h₁, h₂, norm_div, norm_div, norm_pow, norm_pow, norm_mul, Complex.norm_two]
  field_simp
  linear_combination hpar

/-- The Joukowski map sends the annulus `ρ⁻¹ < |w| < ρ` (in particular `1 ≤ |w| < ρ`) into the
Bernstein ellipse `E_ρ`. -/
private theorem joukowski_mem {ρ : ℝ} {w : ℂ} (h₁ : ρ⁻¹ < ‖w‖) (h₂ : ‖w‖ < ρ) :
    (w + w⁻¹) / 2 ∈ bernsteinEllipse ρ := by
  have hρ : 0 < ρ := (norm_nonneg w).trans_lt h₂
  have ht : 0 < ‖w‖ := (inv_pos.mpr hρ).trans h₁
  have hw : w ≠ 0 := norm_pos_iff.mp ht
  change ‖(w + w⁻¹) / 2 - 1‖ + ‖(w + w⁻¹) / 2 + 1‖ < ρ + ρ⁻¹
  rw [joukowski_norm_sum hw]
  have hkey : ρ + ρ⁻¹ - (‖w‖ + ‖w‖⁻¹) = (ρ - ‖w‖) * (ρ * ‖w‖ - 1) / (ρ * ‖w‖) := by
    field_simp
    ring
  have h1 : 1 < ρ * ‖w‖ := by
    have := mul_lt_mul_of_pos_left h₁ hρ
    rwa [mul_inv_cancel₀ hρ.ne'] at this
  have hpos : 0 < (ρ - ‖w‖) * (ρ * ‖w‖ - 1) / (ρ * ‖w‖) := by
    apply div_pos (mul_pos (by linarith) (by linarith)) (mul_pos hρ ht)
  linarith

/-- On the unit circle the Joukowski map is `e^{iθ} ↦ cos θ`. -/
private theorem joukowski_exp (θ : ℝ) :
    (Complex.exp (θ * Complex.I) + (Complex.exp (θ * Complex.I))⁻¹) / 2 =
      ((Real.cos θ : ℝ) : ℂ) := by
  rw [← Complex.exp_neg, Complex.ofReal_cos, Complex.cos]
  ring_nf

private theorem isOpen_bernsteinEllipse (ρ : ℝ) : IsOpen (bernsteinEllipse ρ) :=
  isOpen_lt (by fun_prop) continuous_const

/-- `[-1, 1]` lies in `E_ρ` exactly when `2 < ρ + ρ⁻¹`, since `|c - 1| + |c + 1| = 2` for
`c ∈ [-1, 1]`; this holds in particular for `ρ > 1`. -/
private theorem ofReal_cos_mem {ρ : ℝ} (hρ : 2 < ρ + ρ⁻¹) (θ : ℝ) :
    ((Real.cos θ : ℝ) : ℂ) ∈ bernsteinEllipse ρ := by
  change ‖((Real.cos θ : ℝ) : ℂ) - 1‖ + ‖((Real.cos θ : ℝ) : ℂ) + 1‖ < ρ + ρ⁻¹
  rw [show ((Real.cos θ : ℝ) : ℂ) - 1 = ((Real.cos θ - 1 : ℝ) : ℂ) by push_cast; ring,
    show ((Real.cos θ : ℝ) : ℂ) + 1 = ((Real.cos θ + 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos (by linarith [Real.cos_le_one θ]),
    abs_of_nonneg (by linarith [Real.neg_one_le_cos θ])]
  linarith

/-- The integrand `f((w + w⁻¹) / 2) w^{-k-1}` is complex differentiable where `1 ≤ |w| < ρ`. -/
private theorem differentiableAt_integrand {ρ : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ)) (k : ℕ) {w : ℂ} (h₁ : 1 ≤ ‖w‖)
    (h₂ : ‖w‖ < ρ) :
    DifferentiableAt ℂ (fun w => f ((w + w⁻¹) / 2) * (w ^ (k + 1))⁻¹) w := by
  have hw : w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hJ : DifferentiableAt ℂ (fun w : ℂ => (w + w⁻¹) / 2) w :=
    (differentiableAt_id.add (differentiableAt_inv hw)).div_const 2
  have hfJ : DifferentiableAt ℂ f ((w + w⁻¹) / 2) :=
    hf.differentiableAt ((isOpen_bernsteinEllipse ρ).mem_nhds
      (joukowski_mem ((inv_lt_one_of_one_lt₀ (h₁.trans_lt h₂)).trans_le h₁) h₂))
  exact (hfJ.comp w hJ).mul ((differentiableAt_pow (k + 1)).inv (pow_ne_zero _ hw))

/-- Over the unit circle, the integral of `f((w + w⁻¹) / 2) w^{-k-1}` is
`2 i ∫_0^π f(cos θ) cos(k θ) dθ`. -/
private theorem circleIntegral_integrand {f : ℂ → ℂ}
    (hfc : Continuous (fun θ : ℝ => f (Real.cos θ))) (k : ℕ) :
    (∮ w in C(0, 1), f ((w + w⁻¹) / 2) * (w ^ (k + 1))⁻¹) =
      2 * Complex.I * ∫ θ in (0 : ℝ)..π, f (Real.cos θ) * (Real.cos (k * θ) : ℂ) := by
  let H : ℝ → ℂ := fun θ =>
    Complex.I * (f (Real.cos θ) * Complex.exp (-(k * (θ * Complex.I))))
  have hH : Continuous H := continuous_const.mul (hfc.mul (by fun_prop))
  have hpt (θ : ℝ) : deriv (circleMap 0 1) θ •
      (f ((circleMap 0 1 θ + (circleMap 0 1 θ)⁻¹) / 2) * (circleMap 0 1 θ ^ (k + 1))⁻¹) =
        H θ := by
    rw [deriv_circleMap, circleMap_zero, Complex.ofReal_one, one_mul, joukowski_exp,
      smul_eq_mul]
    have he : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    simp only [H, pow_succ, ← Complex.exp_nat_mul, Complex.exp_neg]
    field_simp
  have hrefl (θ : ℝ) : H θ + H (2 * π - θ) =
      2 * Complex.I * (f (Real.cos θ) * (Real.cos (k * θ) : ℂ)) := by
    have hexp : Complex.exp (-(k * (((2 * π - θ : ℝ) : ℂ) * Complex.I))) =
        Complex.exp (k * θ * Complex.I) := by
      rw [show -(k * (((2 * π - θ : ℝ) : ℂ) * Complex.I)) =
          k * θ * Complex.I + -(k * (2 * π * Complex.I)) by push_cast; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one, mul_one]
    have hcos : ((Real.cos (k * θ) : ℝ) : ℂ) =
        (Complex.exp (k * θ * Complex.I) + Complex.exp (-(k * (θ * Complex.I)))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
      push_cast
      ring_nf
    simp only [H, Real.cos_two_pi_sub, hexp, hcos]
    ring
  calc (∮ w in C(0, 1), f ((w + w⁻¹) / 2) * (w ^ (k + 1))⁻¹)
    _ = ∫ θ in (0 : ℝ)..2 * π, H θ := by
      rw [circleIntegral]
      exact intervalIntegral.integral_congr fun θ _ => hpt θ
    _ = (∫ θ in (0 : ℝ)..π, H θ) + ∫ θ in π..2 * π, H θ :=
      (intervalIntegral.integral_add_adjacent_intervals (hH.intervalIntegrable _ _)
        (hH.intervalIntegrable _ _)).symm
    _ = (∫ θ in (0 : ℝ)..π, H θ) + ∫ θ in (0 : ℝ)..π, H (2 * π - θ) := by
      rw [intervalIntegral.integral_comp_sub_left H (2 * π)]
      congr 2 <;> ring
    _ = ∫ θ in (0 : ℝ)..π, (H θ + H (2 * π - θ)) :=
      (intervalIntegral.integral_add (hH.intervalIntegrable _ _)
        ((hH.comp (by fun_prop)).intervalIntegrable _ _)).symm
    _ = ∫ θ in (0 : ℝ)..π, 2 * Complex.I * (f (Real.cos θ) * (Real.cos (k * θ) : ℂ)) :=
      intervalIntegral.integral_congr fun θ _ => hrefl θ
    _ = _ := intervalIntegral.integral_const_mul _ _

/-- **Chebyshev coefficients of analytic functions** (ATAP Theorem 8.1): if `f` is analytic in the
open Bernstein ellipse `E_ρ`, `ρ > 1`, with `|f| ≤ M` there, then `|a_0| ≤ M` and
`|a_k| ≤ 2 M ρ^{-k}` for every `k`. Theorem 8.1 states the second bound for `k ≥ 1`, a special
case; at `k = 0` it follows from `|a_0| ≤ M ≤ 2 M`. -/
public theorem norm_chebCoeff_le_of_analytic {ρ M : ℝ} (hρ : 1 < ρ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ))
    (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) :
    ‖chebCoeff (fun x => f x) 0‖ ≤ M ∧
      ∀ k : ℕ, ‖chebCoeff (fun x => f x) k‖ ≤ 2 * M * (ρ ^ k)⁻¹ := by
  have hρ0 : 0 < ρ := by linarith
  have hρ2 : 2 < ρ + ρ⁻¹ := by
    have : ρ + ρ⁻¹ - 2 = (ρ - 1) ^ 2 / ρ := by field_simp; ring
    have : 0 < (ρ - 1) ^ 2 / ρ := div_pos (by nlinarith) hρ0
    linarith
  have hfc : Continuous (fun θ : ℝ => f (Real.cos θ)) :=
    hf.continuousOn.comp_continuous (by fun_prop) (ofReal_cos_mem hρ2)
  have hπ : 0 < π := Real.pi_pos
  have h0 : ‖chebCoeff (fun x => f x) 0‖ ≤ M := by
    have hint : ‖∫ θ in (0 : ℝ)..π, f (Real.cos θ) * (Real.cos ((0 : ℕ) * θ) : ℂ)‖ ≤
        M * |π - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
      simpa using hM _ (ofReal_cos_mem hρ2 θ)
    rw [sub_zero, abs_of_pos hπ] at hint
    rw [chebCoeff, ite_eq_left rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    calc 1 / π * ‖∫ θ in (0 : ℝ)..π, f (Real.cos θ) * (Real.cos ((0 : ℕ) * θ) : ℂ)‖
      _ ≤ 1 / π * (M * π) := by gcongr
      _ = M := by field_simp
  refine ⟨h0, fun k ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hM0 : 0 ≤ M := (norm_nonneg _).trans h0
    simp only [pow_zero, inv_one, mul_one]
    linarith
  · have hk0 : k ≠ 0 := by omega
    have hcoef : ‖chebCoeff (fun x => f x) k‖ =
        ‖∮ w in C(0, 1), f ((w + w⁻¹) / 2) * (w ^ (k + 1))⁻¹‖ / π := by
      rw [circleIntegral_integrand hfc k, chebCoeff, ite_eq_right hk0, norm_mul, norm_mul,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        Complex.norm_I, Complex.norm_two]
      field_simp
    have hbound : ∀ s, 1 < s → s < ρ → ‖chebCoeff (fun x => f x) k‖ ≤ 2 * M * (s ^ k)⁻¹ := by
      intro s hs₁ hsρ
      have hd : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖w‖ ≤ s →
          DifferentiableAt ℂ (fun w => f ((w + w⁻¹) / 2) * (w ^ (k + 1))⁻¹) w :=
        fun w h₁ h₂ => differentiableAt_integrand hf k h₁ (h₂.trans_lt hsρ)
      have hann : (∮ w in C(0, s), f ((w + w⁻¹) / 2) * (w ^ (k + 1))⁻¹) =
          ∮ w in C(0, 1), f ((w + w⁻¹) / 2) * (w ^ (k + 1))⁻¹ := by
        refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable one_pos
          hs₁.le countable_empty (fun w hw => ?_) (fun w hw => ?_)
        · simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt] at hw
          exact (hd w hw.2 hw.1).continuousAt.continuousWithinAt
        · simp only [Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, not_le,
            mem_empty_iff_false, not_false_eq_true, and_true] at hw
          exact hd w hw.2.le hw.1.le
      have hsphere : ∀ w ∈ sphere (0 : ℂ) s,
          ‖f ((w + w⁻¹) / 2) * (w ^ (k + 1))⁻¹‖ ≤ M * (s ^ (k + 1))⁻¹ := by
        intro w hw
        rw [mem_sphere_zero_iff_norm] at hw
        rw [norm_mul, norm_inv, norm_pow, hw]
        gcongr
        exact hM _ (joukowski_mem ((inv_lt_one_of_one_lt₀ hρ).trans (by linarith))
          (by linarith))
      have hle := circleIntegral.norm_integral_le_of_norm_le_const (by linarith) hsphere
      rw [hcoef, ← hann]
      calc ‖∮ w in C(0, s), f ((w + w⁻¹) / 2) * (w ^ (k + 1))⁻¹‖ / π
        _ ≤ 2 * π * s * (M * (s ^ (k + 1))⁻¹) / π := by gcongr
        _ = 2 * M * (s ^ k)⁻¹ := by
          have hs : s ≠ 0 := by linarith
          field_simp
          ring
    have hlim : Tendsto (fun s : ℝ => 2 * M * (s ^ k)⁻¹) (𝓝[<] ρ)
        (𝓝 (2 * M * (ρ ^ k)⁻¹)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      exact (((continuous_pow k).continuousAt).inv₀ (pow_ne_zero _ hρ0.ne')).const_mul _
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hρ] with s hs
    exact hbound s hs.1 hs.2

/-- The restriction to `[-1, 1]` of a function analytic in `E_ρ`, `ρ > 1`, is Lipschitz there,
since the complex derivative is continuous on the ellipse. -/
private theorem exists_lipschitzOnWith_of_analytic {ρ : ℝ} (hρ : 1 < ρ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ)) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun y : ℝ ↦ f y) (Icc (-1) 1) := by
  have hρ2 : 2 < ρ + ρ⁻¹ := by
    have h0 : 0 < ρ := by linarith
    have : ρ + ρ⁻¹ - 2 = (ρ - 1) ^ 2 / ρ := by field_simp; ring
    have : 0 < (ρ - 1) ^ 2 / ρ := div_pos (by nlinarith) h0
    linarith
  have hmem : MapsTo (Complex.ofReal : ℝ → ℂ) (Icc (-1) 1) (bernsteinEllipse ρ) := by
    intro y hy
    rw [← Real.cos_arccos hy.1 hy.2]
    exact ofReal_cos_mem hρ2 _
  have hopen := isOpen_bernsteinEllipse ρ
  have hder : ContinuousOn (fun y : ℝ ↦ ‖deriv f (y : ℂ)‖₊) (Icc (-1) 1) :=
    ((hf.deriv hopen).continuousOn.comp Complex.continuous_ofReal.continuousOn hmem).nnNorm
  obtain ⟨L, hL⟩ := isCompact_Icc.bddAbove_image hder
  refine ⟨L, (convex_Icc (-1 : ℝ) 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun y : ℝ ↦ deriv f (y : ℂ)) (fun y hy ↦ ?_) (fun y hy ↦ hL (mem_image_of_mem _ hy))⟩
  exact ((hf.differentiableAt (hopen.mem_nhds (hmem hy))).hasDerivAt.comp_ofReal).hasDerivWithinAt

/-- Under the hypotheses of Theorem 8.1, the absolute values of the Chebyshev coefficients beyond
degree `n` are summable, with sum at most `2 M ρ^{-n} / (ρ - 1)`: they are dominated by the
geometric series `2 M ρ^{-k}`, `k > n`. -/
private theorem tsum_norm_chebCoeff_tail_le {ρ M : ℝ} (hρ : 1 < ρ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ))
    (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) (n : ℕ) :
    Summable (fun k ↦ ‖chebCoeff (fun y : ℝ ↦ f y) (k + (n + 1))‖) ∧
      ∑' k, ‖chebCoeff (fun y : ℝ ↦ f y) (k + (n + 1))‖ ≤ 2 * M * (ρ ^ n)⁻¹ / (ρ - 1) := by
  obtain ⟨L, hLip⟩ := exists_lipschitzOnWith_of_analytic hρ hf
  have hcoeff := (norm_chebCoeff_le_of_analytic hρ hf hM).2
  have hρpos : 0 < ρ := zero_lt_one.trans hρ
  have hgeom := (hasSum_geometric_of_abs_lt_one (r := ρ⁻¹)
    (by rw [abs_of_pos (inv_pos.mpr hρpos)]; exact inv_lt_one_of_one_lt₀ hρ)).mul_left
      (2 * M * (ρ ^ (n + 1))⁻¹)
  have hsum : Summable (fun k ↦ ‖chebCoeff (fun y : ℝ ↦ f y) (k + (n + 1))‖) :=
    (summable_nat_add_iff (n + 1)).mpr (hasSum_chebCoeff_of_lipschitz hLip).1
  refine ⟨hsum, (hasSum_le (fun k ↦ ?_) hsum.hasSum hgeom).trans_eq ?_⟩
  · calc ‖chebCoeff (fun y : ℝ ↦ f y) (k + (n + 1))‖ ≤ 2 * M * (ρ ^ (k + (n + 1)))⁻¹ :=
          hcoeff _
      _ = _ := by rw [pow_add, mul_inv, inv_pow]; ring
  · have hfactor : ρ⁻¹ * (1 - ρ⁻¹)⁻¹ = (ρ - 1)⁻¹ := by
      rw [← mul_inv, mul_sub, mul_one, mul_inv_cancel₀ hρpos.ne']
    simp only [pow_succ, mul_inv, mul_assoc, hfactor, div_eq_mul_inv]

/-- **Convergence of Chebyshev projections for analytic functions** (ATAP Theorem 8.2, first
bound): under the hypotheses of Theorem 8.1, `|f(x) - f_n(x)| ≤ 2 M ρ^{-n} / (ρ - 1)` on
`[-1, 1]`. -/
public theorem norm_sub_chebProj_le_of_analytic {ρ M : ℝ} (hρ : 1 < ρ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ))
    (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    ‖f x - chebProj (fun y => f y) n x‖ ≤ 2 * M * (ρ ^ n)⁻¹ / (ρ - 1) := by
  obtain ⟨L, hLip⟩ := exists_lipschitzOnWith_of_analytic hρ hf
  obtain ⟨hsum, hle⟩ := tsum_norm_chebCoeff_tail_le hρ hf hM n
  refine ((hasSum_chebCoeff_tail_of_lipschitz hLip n hx).norm_le_of_bounded hsum.hasSum
    fun k ↦ ?_).trans hle
  have hT : ‖(((Chebyshev.T ℝ (k + (n + 1))).eval x : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Chebyshev.abs_eval_T_real_le_one _ (abs_le.mpr hx)
  rw [norm_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hT (norm_nonneg _)

/-- **Convergence of Chebyshev interpolants for analytic functions** (ATAP Theorem 8.2, second
bound): under the hypotheses of Theorem 8.1, `|f(x) - p_n(x)| ≤ 4 M ρ^{-n} / (ρ - 1)` on
`[-1, 1]`, for every `n`. Theorem 8.2 states this for `n ≥ 1`, a special case. -/
public theorem norm_sub_chebInterp_le_of_analytic {ρ M : ℝ} (hρ : 1 < ρ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ))
    (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (-1) 1) :
    ‖f x - (chebInterp (fun y => f y) n).eval (x : ℂ)‖ ≤ 4 * M * (ρ ^ n)⁻¹ / (ρ - 1) := by
  obtain ⟨L, hLip⟩ := exists_lipschitzOnWith_of_analytic hρ hf
  calc ‖f x - (chebInterp (fun y => f y) n).eval (x : ℂ)‖
      ≤ 2 * ∑' k, ‖chebCoeff (fun y : ℝ ↦ f y) (k + (n + 1))‖ :=
        norm_sub_chebInterp_le_of_lipschitz hLip hx
    _ ≤ 2 * (2 * M * (ρ ^ n)⁻¹ / (ρ - 1)) := by
        gcongr
        exact (tsum_norm_chebCoeff_tail_le hρ hf hM n).2
    _ = 4 * M * (ρ ^ n)⁻¹ / (ρ - 1) := by ring

private theorem cos_focal_sum (z : ℂ) :
    ‖Complex.cos z - 1‖ + ‖Complex.cos z + 1‖ = 2 * Real.cosh z.im := by
  have h := joukowski_norm_sum (Complex.exp_ne_zero (z * Complex.I))
  have he : (Complex.exp (z * Complex.I) + (Complex.exp (z * Complex.I))⁻¹) / 2 =
      Complex.cos z := by rw [← Complex.exp_neg, Complex.cos]; ring_nf
  rw [he, Complex.norm_exp, Complex.mul_I_re, Real.exp_neg, inv_inv] at h
  rw [Real.cosh_eq, Real.exp_neg]; linarith

private theorem cos_upper_rep (z : ℂ) : ∃ w : ℂ, w.re ∈ Ico 0 (2 * Real.pi) ∧
    w.im = |z.im| ∧ Complex.cos w = Complex.cos z := by
  let v := if 0 ≤ z.im then z else -z
  have hv : v.im = |z.im| := by
    by_cases h : 0 ≤ z.im
    · simp [v, h, abs_of_nonneg h]
    · simp [v, h, abs_of_neg (lt_of_not_ge h)]
  have hc : Complex.cos v = Complex.cos z := by unfold v; split <;> simp
  let k := ⌊v.re / (2 * Real.pi)⌋
  let w := v + ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ))
  have hr : w.re = v.re - k * (2 * Real.pi) := by simp [w, sub_eq_add_neg]
  have hp : 0 < 2 * Real.pi := by positivity
  exact ⟨w, hr ▸ ⟨Int.sub_floor_div_mul_nonneg _ hp, Int.sub_floor_div_mul_lt _ hp⟩,
    by simpa [w] using hv, (Complex.cos_add_int_mul_two_pi v (-k)).trans hc⟩

private theorem cos_inj_upper {z w : ℂ} (hz : z.re ∈ Ico 0 (2 * Real.pi))
    (hw : w.re ∈ Ico 0 (2 * Real.pi)) (hz' : 0 < z.im) (hw' : 0 < w.im)
    (he : Complex.cos z = Complex.cos w) : z = w := by
  obtain ⟨k, hk | hk⟩ := Complex.cos_eq_cos_iff.mp he
  · have h := congrArg Complex.re hk
    simp at h
    have hzero : k = 0 := by
      rcases lt_trichotomy k 0 with hn | h₀ | hp
      · have hl : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        nlinarith [mul_le_mul_of_nonneg_right hl Real.pi_pos.le, hz.2, hw.1]
      · exact h₀
      · have hl : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        nlinarith [mul_le_mul_of_nonneg_right hl Real.pi_pos.le, hw.2, hz.1]
    simpa [hzero] using hk.symm
  · have hi := congrArg Complex.im hk
    simp at hi; linarith

private theorem cos_mem_real_segment (z : ℂ) :
    Complex.cos z ∈ (fun x : ℝ => (x : ℂ)) '' Icc (-1) 1 ↔ z.im = 0 := by
  constructor
  · rintro ⟨x, hx, he⟩
    have h := cos_focal_sum z
    rw [← he, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_nonneg (by linarith [hx.1])] at h
    have hh : Real.cosh z.im ≤ Real.cosh 0 := by rw [Real.cosh_zero]; linarith
    simpa using Real.cosh_le_cosh.mp hh
  · intro hi
    have hz : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hi])
    refine ⟨Real.cos z.re, ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩, ?_⟩
    exact (Complex.ofReal_cos _).trans (congrArg Complex.cos hz)

/-- **One period of complex cosine parametrizes a focal ellipse without repetition.**
For $h>0$, cosine maps $\{x+ih:0\le x<2\pi\}$ bijectively onto the ellipse of points $w$
whose distances to $1$ and $-1$ sum to $2\cosh h$.

Source: proved here using the Joukowski focal-distance identity. Jiří Lebl,
[*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.4, Exercise 11.4.3,
p. 168, asks to complete the unit-circle parametrization by $e^{ix}$, using rotation by $\pi$
or $-\pi$ for the left half. The positive-height cosine bijection is derived here. -/
public theorem bijOn_cos_horizontal_ellipse {h : ℝ} (hh : 0 < h) :
    BijOn Complex.cos {z : ℂ | z.re ∈ Ico 0 (2 * Real.pi) ∧ z.im = h}
      {w : ℂ | ‖w - 1‖ + ‖w + 1‖ = 2 * Real.cosh h} := by
  refine ⟨fun z hz => (cos_focal_sum z).trans (by rw [hz.2]), ?_, ?_⟩
  · intro z hz w hw he
    exact cos_inj_upper hz.1 hw.1 (hz.2 ▸ hh) (hw.2 ▸ hh) he
  · intro w hw
    obtain ⟨z, rfl⟩ := Complex.cos_surjective w
    obtain ⟨v, hv, hi, he⟩ := cos_upper_rep z
    have hq : Real.cosh z.im = Real.cosh h := by
      change ‖Complex.cos z - 1‖ + ‖Complex.cos z + 1‖ = 2 * Real.cosh h at hw
      linarith [cos_focal_sum z]
    have habs := le_antisymm (Real.cosh_le_cosh.mp hq.le) (Real.cosh_le_cosh.mp hq.ge)
    exact ⟨v, ⟨hv, hi.trans (by simpa [abs_of_pos hh] using habs)⟩, he⟩

/-- **Cosine bijects a half-open period strip onto a slit Bernstein ellipse.** For $h>0$ the
rectangle $0\le\Re z<2\pi$, $0<\Im z<h$ maps bijectively under cosine onto the open Bernstein
ellipse of parameter $e^h$ with the closed real segment $[-1,1]$ removed.

Source: proved here. Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf),
v6.3, §11.4, Exercise 11.4.3, p. 168, asks for surjectivity of the unit-circle parametrization
and suggests rotations by $\pm\pi$. The slit ellipse, imaginary-height bound and uniqueness
on a half-open period are derived here. -/
public theorem bijOn_cos_strip_slit_bernsteinEllipse {h : ℝ} (hh : 0 < h) :
    BijOn Complex.cos {z : ℂ | z.re ∈ Ico 0 (2 * Real.pi) ∧ z.im ∈ Ioo 0 h}
      (bernsteinEllipse (Real.exp h) \ ((fun x : ℝ => (x : ℂ)) '' Icc (-1) 1)) := by
  have hmem (z : ℂ) : Complex.cos z ∈ bernsteinEllipse (Real.exp h) ↔ |z.im| < h := by
    change ‖Complex.cos z - 1‖ + ‖Complex.cos z + 1‖ < _ ↔ _
    have hh' : Real.exp h + (Real.exp h)⁻¹ = 2 * Real.cosh h := by
      rw [Real.cosh_eq, Real.exp_neg]; ring
    rw [cos_focal_sum, hh', mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2),
      Real.cosh_lt_cosh, abs_of_pos hh]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    exact ⟨(hmem z).mpr (by simpa [abs_of_pos hz.2.1] using hz.2.2),
      fun hm => hz.2.1.ne' ((cos_mem_real_segment z).mp hm)⟩
  · intro z hz w hw he; exact cos_inj_upper hz.1 hw.1 hz.2.1 hw.2.1 he
  · intro w hw
    obtain ⟨z, rfl⟩ := Complex.cos_surjective w
    obtain ⟨v, hv, hi, he⟩ := cos_upper_rep z
    exact ⟨v, ⟨hv, hi ▸ ⟨abs_pos.mpr (fun hz => hw.2 ((cos_mem_real_segment z).mpr hz)),
      (hmem z).mp hw.1⟩⟩, he⟩

end MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted
