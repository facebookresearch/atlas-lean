/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Minors
public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.GramCurvature
public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Zeros
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp

/-!
# A periodic weight from a minor

Dividing the squared norm of an untwisted minor by the norm of the flat
Gram determinant cancels the change of frame. We also divide by a monomial
in the height to control growth.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

variable {V : ModuleCat.{0} ℚ} {C : RationalComplexification V}
  {r : ℕ} {e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)} {w : ℤ}
  (H : PolarizedPeriodVariation C e w)

local notation "E" => EuclideanSpace ℂ (Fin r)

variable {b k : ℕ} {z : ℂ} {p : ℤ}
local notation "L" => EuclideanSpace ℂ (Fin r) →L[ℂ] ℂ
local notation "π₁" => Function.Periodic.qParam 1

/-- The square of the norm of a complex differentiable function at one
of its zeros can be divided continuously by the distance to the image
of that zero under the exponential covering. -/
theorem divide_square {g : ℂ → ℂ} (dg : DifferentiableAt ℂ g z) (hg : g z = 0) :
    ContinuousAt (fun t => ‖g t‖ ^ 2 / ‖π₁ t - π₁ z‖) z := by
  let a := 2 * Real.pi * Complex.I
  have dq : HasDerivAt π₁ (π₁ z * a) z := by
    change HasDerivAt (fun t => π₁ t) _ z
    simpa only [Function.Periodic.qParam, Complex.ofReal_one, div_one, mul_one, a] using
      ((hasDerivAt_id' z).const_mul a).cexp
  have hn : π₁ z * a ≠ 0 :=
    mul_ne_zero (Function.Periodic.qParam_ne_zero _) Complex.two_pi_I_ne_zero
  have h := (dg.hasDerivAt.tendsto_slope.norm.div dq.tendsto_slope.norm
    (norm_ne_zero_iff.mpr hn)).mul
      (dg.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds)
  rw [hg, norm_zero, mul_zero] at h
  rw [continuousAt_iff_punctured_nhds]
  simp only [sub_self, norm_zero, div_zero]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htz : t - z ≠ 0 := sub_ne_zero.mpr ht
  simp only [Pi.div_apply, slope_def_field, hg, sub_zero, norm_div]
  rw [div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr htz), div_mul_eq_mul_div, sq]

/-- Local analytic frames of the prescribed rank at a point of positive
height, using the constancy of the level rank. -/
theorem local_frame (hk : Module.finrank ℂ (level H p Complex.I) = k) (hz : 0 < z.im) :
    ∃ s : Fin k → ℂ → E, (∀ i, AnalyticAt ℂ (s i) z) ∧
      ∀ᶠ t in nhds z, IsFrame (level H p t) (fun i => s i t) := by
  obtain ⟨ε, hε, _, n, s, ds, he⟩ := H.holomorphic z hz p
  have h : k = n := by
    rw [← hk, level_rank H (by simp) hz, level, (he z (Metric.mem_ball_self hε)).2,
      finrank_span_eq_card (he z (Metric.mem_ball_self hε)).1, Fintype.card_fin]
  subst n
  refine ⟨s, fun i => (ds i).analyticAt (Metric.ball_mem_nhds _ hε), ?_⟩
  filter_upwards [Metric.ball_mem_nhds z hε] with t ht using ⟨(he t ht).1, (he t ht).2⟩

/-- A weight for a minor of size `k`. On the upper half-plane we sample in
a chosen family of `k` vectors, a frame when the rank is `k`. Elsewhere the
value is zero. -/
def weight (b : ℕ) (p : ℤ) (l : Fin k → L) (D : ℝ) (n : ℕ) (z : ℂ) : ℝ :=
  if 0 < z.im then
    let s := Classical.epsilon (IsFrame (level H p z) : (Fin k → E) → Prop)
    ‖minor H b z s l‖ ^ 2 / (D * z.im ^ n * ‖(gram H s).det‖)
  else 0

/-- At a positive height the weight can be computed in any frame of the
level of the specified size. -/
theorem weight_eq (b : ℕ) (l : Fin k → L) (D : ℝ) (n : ℕ) (hz : 0 < z.im)
    {s : Fin k → E} (hs : IsFrame (level H p z) s) :
    weight H b p l D n z = ‖minor H b z s l‖ ^ 2 / (D * z.im ^ n * ‖(gram H s).det‖) := by
  let u := Classical.epsilon (IsFrame (level H p z) : (Fin k → E) → Prop)
  have hu : IsFrame (level H p z) u := Classical.epsilon_spec ⟨s, hs⟩
  obtain ⟨A, ha, rfl⟩ := hu.transition hs
  rw [minor_combine, gram_scale, norm_mul, mul_pow, mul_left_comm (D * z.im ^ n),
    mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)), weight, ite_eq_left hz]

/-- If the deck difference has zero `b`th power, the weight of an order-`b` minor of size
equal to the level rank at `i` has period one. -/
theorem weight_periodic (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0)
    (hk : Module.finrank ℂ (level H p Complex.I) = k) (l : Fin k → L) (D : ℝ) (n : ℕ) :
    Function.Periodic (weight H b p l D n) 1 := by
  intro z
  have he : (z + 1).im = z.im := by simp
  by_cases hz : 0 < z.im
  · obtain ⟨s, _, hs⟩ := local_frame H hk hz
    have hs' := hs.self_of_nhds
    have hu := hs'.image (flow_injective H hT 1)
    rw [← flow_level H hT hz] at hu
    rw [weight_eq H b l D n (by rwa [he]) hu, weight_eq H b l D n hz hs', minor_period H hT,
      flow_gram H hT, he]
  simp only [weight, he, ite_eq_right hz]

/-- Near any positive height a weight at the correct rank is the squared
norm of an analytic function divided by a height monomial and the norm
of a nonvanishing C² function. The latter's logarithmic Laplacian is
controlled by the horizontal density. -/
theorem weight_chart (b : ℕ) (hk : Module.finrank ℂ (level H p Complex.I) = k)
    (l : Fin k → L) (D : ℝ) (n : ℕ) (hz : 0 < z.im) :
    ∃ g j : ℂ → ℂ, AnalyticAt ℂ g z ∧ ContDiffAt ℝ 2 j z ∧ j z ≠ 0 ∧
      Laplacian.laplacian (fun t => Real.log ‖j t‖) z ∈
        Set.Icc (-4 * (density H z).re) 0 ∧
      Filter.EventuallyEq (nhds z) (weight H b p l D n)
        (fun t => ‖g t‖ ^ 2 / (D * t.im ^ n * ‖j t‖)) := by
  obtain ⟨s, ds, hs⟩ := local_frame H hk hz
  refine ⟨fun t => minor H b t (fun i => s i t) l, fun t => (gram H (fun i => s i t)).det,
    ?_, gram_det_smooth H ds, gram_ne H hz hs.self_of_nhds, ?_, ?_⟩
  · apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    have hds : ∀ᶠ t in nhds z, ∀ i, DifferentiableAt ℂ (s i) t :=
      Filter.eventually_all.mpr fun i =>
        Complex.analyticAt_iff_eventually_differentiableAt.mp (ds i)
    filter_upwards [hds] with t ht using minor_differentiable H b ht l
  · rw [gram_laplacian H hz ds hs]
    obtain ⟨hl, hu⟩ := project_energy H hz p
    rw [neg_mul, ← mul_neg]
    exact ⟨mul_le_mul_of_nonneg_left hl (by norm_num),
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) hu⟩
  filter_upwards [hs, Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)]
    with t ht ht' using weight_eq H b l D n ht' ht

/-- At positive height and the correct rank, with positive scale factor,
the weight is continuous. At each zero it remains continuous after division
by the distance from its exponential image. -/
theorem weight_continuous (b : ℕ) (hk : Module.finrank ℂ (level H p Complex.I) = k)
    (l : Fin k → L) {D : ℝ} (hD : 0 < D) (n : ℕ) (hz : 0 < z.im) :
    ContinuousAt (weight H b p l D n) z ∧ (weight H b p l D n z = 0 →
      ContinuousAt (fun t => weight H b p l D n t / ‖π₁ t - π₁ z‖) z) := by
  obtain ⟨g, j, dg, dj, hn, _, he⟩ := weight_chart H b hk l D n hz
  have hd : ContinuousAt (fun t : ℂ => D * t.im ^ n * ‖j t‖) z :=
    (continuousAt_const.mul (Complex.continuous_im.continuousAt.pow n)).mul
      dj.continuousAt.norm
  have hne : D * z.im ^ n * ‖j z‖ ≠ 0 := by positivity
  refine ⟨((dg.continuousAt.norm.pow 2).div hd hne).congr_of_eventuallyEq he, fun h => ?_⟩
  rw [he.self_of_nhds, div_eq_zero_iff] at h
  have hg : g z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (h.resolve_right hne))
  apply ((divide_square dg.differentiableAt hg).div hd hne).congr_of_eventuallyEq
  filter_upwards [he] with t ht
  rw [ht, Pi.div_apply, div_right_comm]

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
