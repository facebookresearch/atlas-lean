/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Great circles of a round sphere

Let `γ` be a `C²` curve in `EuclideanSpace ℝ (Fin (n + 1))` that stays on the sphere of radius
`R > 0` about the origin. Say that `γ` *has radial acceleration*
(`MathlibExt.Geometry.SphereGreatCircles.HasRadialAcceleration`) if `γ'' t` is always a multiple
of the position vector `γ t`, equivalently orthogonal to the tangent hyperplane of the sphere at
`γ t`. This file proves that the curves with radial acceleration and nonzero initial velocity are
exactly the curves `t ↦ (cos (a t)) p + (sin (a t)) w` with `a ≠ 0` and `p`, `w` orthogonal of
norm `R`, and that the image of such a curve is a great circle — the intersection of the sphere
with a plane through the origin — with every great circle arising this way.

The statements are extrinsic. Lee's Proposition 5.27 characterises the geodesics of the round
sphere; this file proves the extrinsic classification of curves with radial acceleration as
explicit great-circle curves, and that their images are great circles. For a Riemannian metric a
geodesic is a curve with vanishing covariant acceleration, which for the round sphere as a
submanifold of Euclidean space is the condition used here, but neither Mathlib nor ATLAS equips
the sphere with a Riemannian metric or a Levi-Civita connection, so nothing is stated in terms of
`Manifold.IsGeodesicVelocityCurve`. Note also that `deriv` is `0` where a function is not
differentiable, so `HasRadialAcceleration` holds trivially at every time where the derivative
function `deriv γ` is not differentiable. This is a condition on `deriv γ`, not on `γ`: where `γ`
itself is not differentiable, `deriv γ` takes the value `0` there but may still be differentiable,
with a derivative off the line through `γ t`.

## Main definitions

* `MathlibExt.Geometry.SphereGreatCircles.tangentSubspace x`: the tangent hyperplane at `x`, the
  orthogonal complement of `ℝ ∙ x`.
* `MathlibExt.Geometry.SphereGreatCircles.HasRadialAcceleration γ`: `γ'' t ∈ ℝ ∙ γ t` for all
  `t`.
* `MathlibExt.Geometry.SphereGreatCircles.greatCircleCurve p w a`:
  `t ↦ (cos (a t)) p + (sin (a t)) w`.
* `MathlibExt.Geometry.SphereGreatCircles.greatCircleSet R P`: the intersection of the sphere of
  radius `R` with a subspace `P`.

## Main results

* `MathlibExt.Geometry.SphereGreatCircles.greatCircleCurve_spec`: for a point `p` of the sphere and
  a nonzero tangent vector `v` at `p`, an explicit curve with initial data `(p, v)` on the sphere
  that has radial acceleration, constant speed, is periodic, and runs in a great circle.
* `MathlibExt.Geometry.SphereGreatCircles.eq_greatCircleCurve`: conversely, every `C²` curve on
  the sphere with radial acceleration and nonzero initial velocity is such a curve, with explicit
  `a > 0` and `w`.
* `MathlibExt.Geometry.SphereGreatCircles.range_greatCircleCurve` and
  `exists_greatCircleCurve_range_eq`: the image of such a curve is a great circle, and every great
  circle arises this way.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Proposition 5.27, which
  characterises the geodesics of the round sphere.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open scoped ContDiff RealInnerProductSpace

namespace MathlibExt.Geometry.SphereGreatCircles

variable {n : ℕ} {R : ℝ}

/-- The tangent hyperplane at a point `x` of a sphere centred at the origin: the orthogonal
complement of the line through `x`. Mathlib's `range_mfderiv_coe_sphere` identifies this with the
range of the differential of the inclusion of the unit sphere. -/
noncomputable def tangentSubspace (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  (ℝ ∙ x)ᗮ

/-- A curve in `EuclideanSpace ℝ (Fin (n + 1))` *has radial acceleration* if at every time its
second derivative is a multiple of its position vector, equivalently orthogonal to
`tangentSubspace (γ t)`. Background, not proved here: for a twice-differentiable curve on a sphere
centred at the origin this is the extrinsic form of the geodesic equation (see the module overview).
Since `deriv` is `0` where a function is not differentiable, the outer derivative defaults to `0`,
and the condition holds trivially, at every time where the derivative function `deriv γ` is not
differentiable; nondifferentiability of `γ` itself does not force this. -/
def HasRadialAcceleration (γ : ℝ → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  ∀ t, deriv (fun s ↦ deriv γ s) t ∈ ℝ ∙ γ t

/-- The intersection of the sphere of radius `R` about the origin with a linear subspace `P`; for
a plane `P` this is a great circle. -/
noncomputable def greatCircleSet (R : ℝ) (P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R ∩ ↑P

/-- The curve `t ↦ (cos (a t)) p + (sin (a t)) w`. For `R > 0` and `p` and `w` orthogonal of norm
`R` it runs along the great circle cut out of the sphere of radius `R` by the plane they span, with
signed angular velocity `a` (angular speed `|a|`). -/
noncomputable def greatCircleCurve (p w : EuclideanSpace ℝ (Fin (n + 1)))
    (a t : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  Real.cos (a * t) • p + Real.sin (a * t) • w

/-- If `p` and `w` are orthogonal and both have norm `R`, then for all real `α`, `β`,
`‖α • p + β • w‖ ^ 2 = (α ^ 2 + β ^ 2) * R ^ 2`. -/
private theorem norm_sq_smul_add_smul {p w : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : ‖p‖ = R) (hw : ‖w‖ = R) (horth : inner ℝ p w = 0) (α β : ℝ) :
    ‖α • p + β • w‖ ^ 2 = (α ^ 2 + β ^ 2) * R ^ 2 := by
  have h : inner ℝ (α • p) (β • w) = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, horth, mul_zero, mul_zero]
  have hpyth : ‖α • p + β • w‖ ^ 2 = ‖α • p‖ ^ 2 + ‖β • w‖ ^ 2 := by
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real h
  rw [hpyth]
  simp only [norm_smul, Real.norm_eq_abs, hp, hw, mul_pow, sq_abs]
  ring

/-- For `R > 0`, if `p` and `w` are orthogonal of norm `R`, the curve `greatCircleCurve p w a` stays
on the sphere of radius `R` about the origin. -/
theorem greatCircleCurve_mem_sphere
    (hR : 0 < R) {p w : EuclideanSpace ℝ (Fin (n + 1))} (hp : ‖p‖ = R)
    (hw : ‖w‖ = R) (horth : inner ℝ p w = 0) (a t : ℝ) :
    greatCircleCurve p w a t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R := by
  rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) hR.le two_ne_zero, greatCircleCurve,
    norm_sq_smul_add_smul hp hw horth, Real.cos_sq_add_sin_sq, one_mul]

/-- The curve `greatCircleCurve p w a` is smooth. -/
theorem contDiff_greatCircleCurve
    (p w : EuclideanSpace ℝ (Fin (n + 1))) (a : ℝ) :
    ContDiff ℝ ∞ (fun t => greatCircleCurve p w a t) := by
  unfold greatCircleCurve
  fun_prop

/-- The derivative of `greatCircleCurve p w a` at `t` is
`(-a sin (a t)) p + (a cos (a t)) w`. -/
theorem hasDerivAt_greatCircleCurve
    (p w : EuclideanSpace ℝ (Fin (n + 1))) (a t : ℝ) :
    HasDerivAt (fun s => greatCircleCurve p w a s)
      ((-a * Real.sin (a * t)) • p + (a * Real.cos (a * t)) • w) t := by
  have hmul : HasDerivAt (fun s : ℝ => a * s) a t := hasDerivAt_const_mul a
  exact ((hmul.cos.smul_const p).add (hmul.sin.smul_const w)).congr_deriv (by module)

/-- The velocity of `greatCircleCurve p w a`, as an equation for `deriv`. -/
theorem deriv_greatCircleCurve
    (p w : EuclideanSpace ℝ (Fin (n + 1))) (a t : ℝ) :
    deriv (fun s => greatCircleCurve p w a s) t =
      (-a * Real.sin (a * t)) • p + (a * Real.cos (a * t)) • w :=
  (hasDerivAt_greatCircleCurve p w a t).deriv

/-- The acceleration of `greatCircleCurve p w a` is `-a²` times its position. -/
theorem deriv_deriv_greatCircleCurve
    (p w : EuclideanSpace ℝ (Fin (n + 1))) (a t : ℝ) :
    deriv (fun s => deriv (fun u => greatCircleCurve p w a u) s) t =
      (-(a ^ 2)) • greatCircleCurve p w a t := by
  simp_rw [deriv_greatCircleCurve]
  have hmul : HasDerivAt (fun s : ℝ => a * s) a t := hasDerivAt_const_mul a
  refine (((hmul.sin.const_mul (-a)).smul_const p).add
    ((hmul.cos.const_mul a).smul_const w)).deriv.trans ?_
  unfold greatCircleCurve
  module

private theorem greatCircleCurve_zero
    (p w : EuclideanSpace ℝ (Fin (n + 1))) (a : ℝ) :
    greatCircleCurve p w a 0 = p := by
  simp [greatCircleCurve]

private theorem deriv_greatCircleCurve_zero
    (p w : EuclideanSpace ℝ (Fin (n + 1))) (a : ℝ) :
    deriv (fun s => greatCircleCurve p w a s) 0 = a • w := by
  rw [deriv_greatCircleCurve]
  simp

/-- For `R > 0`, if `p` and `w` are orthogonal of norm `R`, the curve `greatCircleCurve p w a` has
constant speed `|a| R`. -/
theorem greatCircleCurve_speed (hR : 0 < R)
    {p w : EuclideanSpace ℝ (Fin (n + 1))} (hp : ‖p‖ = R) (hw : ‖w‖ = R)
    (horth : inner ℝ p w = 0) (a t : ℝ) :
    ‖deriv (fun s => greatCircleCurve p w a s) t‖ = |a| * R := by
  rw [← pow_left_inj₀ (norm_nonneg _) (mul_nonneg (abs_nonneg a) hR.le) two_ne_zero,
    deriv_greatCircleCurve, norm_sq_smul_add_smul hp hw horth, mul_pow |a| R, sq_abs]
  linear_combination (a ^ 2 * R ^ 2) * Real.cos_sq_add_sin_sq (a * t)

/-- For `a ≠ 0`, the curve `greatCircleCurve p w a` is periodic with period `2 π / a`. -/
theorem greatCircleCurve_periodic
    (p w : EuclideanSpace ℝ (Fin (n + 1))) {a : ℝ} (ha : a ≠ 0) :
    Function.Periodic (fun t => greatCircleCurve p w a t)
      (2 * Real.pi / a) := by
  intro t
  have harg : a * (t + 2 * Real.pi / a) = a * t + 2 * Real.pi := by
    field_simp
  simp only [greatCircleCurve, harg, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

/-- For `R > 0`, if `p` and `w` are orthogonal of norm `R`, the curve `greatCircleCurve p w a` stays
in the great circle cut out by the plane they span. -/
theorem greatCircleCurve_mem_greatCircleSet
    (hR : 0 < R) {p w : EuclideanSpace ℝ (Fin (n + 1))} (hp : ‖p‖ = R)
    (hw : ‖w‖ = R) (horth : inner ℝ p w = 0) (a t : ℝ) :
    greatCircleCurve p w a t ∈
      greatCircleSet R (Submodule.span ℝ {p, w}) :=
  ⟨greatCircleCurve_mem_sphere hR hp hw horth a t, Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩⟩

/-- The acceleration of `greatCircleCurve p w a` is a multiple of its position, so the curve has
radial acceleration. -/
theorem hasRadialAcceleration_greatCircleCurve (p w : EuclideanSpace ℝ (Fin (n + 1))) (a : ℝ) :
    HasRadialAcceleration (fun t => greatCircleCurve p w a t) := by
  intro t
  rw [deriv_deriv_greatCircleCurve]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- For `R > 0` and `v ≠ 0`, the vector `(R / ‖v‖) • v` has norm `R`, and scaling it by `‖v‖ / R`
gives back `v`. -/
private theorem norm_rescale_and_smul_rescale (hR : 0 < R)
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0) :
    ‖(R / ‖v‖) • v‖ = R ∧ (‖v‖ / R) • (R / ‖v‖) • v = v := by
  have hv' := norm_ne_zero_iff.mpr hv
  rw [norm_smul, norm_div, norm_norm, Real.norm_of_nonneg hR.le, div_mul_cancel₀ _ hv',
    smul_smul, div_mul_div_cancel₀ hR.ne', div_self hv', one_smul]
  exact ⟨rfl, rfl⟩

/-- **Great circles through a point with a given velocity.** Let `p` be on the sphere of radius
`R > 0` about the origin and let `v ≠ 0` be tangent there. With `a = ‖v‖ / R` and
`v̂ = (R / ‖v‖) • v`, the curve `γ = greatCircleCurve p v̂ a` satisfies `γ 0 = p` and
`γ' 0 = v`, stays on the sphere, has radial acceleration, has constant speed `‖v‖`, is periodic
with period `2 π / a`, and stays in the great circle cut out by the plane spanned by `p` and
`v̂`. -/
theorem greatCircleCurve_spec (hR : 0 < R)
    {p v : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R)
    (hv : v ∈ tangentSubspace p) (hvn : v ≠ 0) {a : ℝ} (ha : a = ‖v‖ / R)
    {vhat : EuclideanSpace ℝ (Fin (n + 1))} (hvhat : vhat = (R / ‖v‖) • v) :
    (fun t => greatCircleCurve p vhat a t) 0 = p ∧
    deriv (fun t => greatCircleCurve p vhat a t) 0 = v ∧
    (∀ t, greatCircleCurve p vhat a t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R) ∧
    HasRadialAcceleration (fun t => greatCircleCurve p vhat a t) ∧
    (∀ t, ‖deriv (fun s => greatCircleCurve p vhat a s) t‖ = ‖v‖) ∧
    Function.Periodic (fun t => greatCircleCurve p vhat a t)
      (2 * Real.pi / a) ∧
    (∀ t, greatCircleCurve p vhat a t ∈
      greatCircleSet R (Submodule.span ℝ {p, vhat})) := by
  subst ha hvhat
  have hp_norm : ‖p‖ = R := mem_sphere_zero_iff_norm.mp hp
  have ha_pos : 0 < ‖v‖ / R := div_pos (norm_pos_iff.mpr hvn) hR
  obtain ⟨hvhat_norm, hvhat_smul⟩ := norm_rescale_and_smul_rescale hR hvn
  have hvhat_inner : inner ℝ p ((R / ‖v‖) • v) = 0 := by
    rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv, mul_zero]
  refine ⟨greatCircleCurve_zero _ _ _, (deriv_greatCircleCurve_zero _ _ _).trans hvhat_smul,
    greatCircleCurve_mem_sphere hR hp_norm hvhat_norm hvhat_inner _,
    hasRadialAcceleration_greatCircleCurve _ _ _, fun t => ?_,
    greatCircleCurve_periodic _ _ ha_pos.ne',
    greatCircleCurve_mem_greatCircleSet hR hp_norm hvhat_norm hvhat_inner _⟩
  rw [greatCircleCurve_speed hR hp_norm hvhat_norm hvhat_inner, abs_of_pos ha_pos,
    div_mul_cancel₀ _ hR.ne']

/-- **Curves with radial acceleration on a sphere parametrise great circles.** Let `γ` be a
`C²` curve on the sphere of radius `R > 0` about the origin whose acceleration is always a
multiple of its position, with `γ' 0 ≠ 0`. Then `γ = greatCircleCurve (γ 0) w a` for
`a = ‖γ' 0‖ / R > 0` and `w = (R / ‖γ' 0‖) • γ' 0`, which has norm `R` and is orthogonal to
`γ 0`. With `MathlibExt.Geometry.SphereGreatCircles.greatCircleCurve_spec` this says that such
curves are exactly the curves `greatCircleCurve p w a` with `a ≠ 0` and `p`, `w` orthogonal of
norm `R`. -/
theorem eq_greatCircleCurve (hR : 0 < R)
    (γ : ℝ → EuclideanSpace ℝ (Fin (n + 1))) (hγ : ContDiff ℝ 2 γ)
    (hγmem : ∀ t, γ t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R)
    (hgeo : HasRadialAcceleration γ)
    (hv0 : deriv γ 0 ≠ 0) :
    ∃ a w, a = ‖deriv γ 0‖ / R ∧ w = (R / ‖deriv γ 0‖) • deriv γ 0 ∧ 0 < a ∧ ‖w‖ = R ∧
      inner ℝ (γ 0) w = 0 ∧ ∀ t, γ t = greatCircleCurve (γ 0) w a t := by
  have h1 (t : ℝ) : HasDerivAt γ (deriv γ t) t :=
    (hγ.differentiable (by norm_num) t).hasDerivAt
  have h2 (t : ℝ) : HasDerivAt (deriv γ) (deriv (deriv γ) t) t :=
    (((contDiff_succ_iff_deriv (n := 1)).mp hγ).2.2.differentiable one_ne_zero t).hasDerivAt
  have hnorm (t : ℝ) : ‖γ t‖ = R := mem_sphere_zero_iff_norm.mp (hγmem t)
  have htan (t : ℝ) : inner ℝ (γ t) (deriv γ t) = 0 := by
    have h := (h1 t).norm_sq.unique
      ((hasDerivAt_const t (R ^ 2)).congr_of_eventuallyEq (.of_forall fun s => by simp [hnorm s]))
    linarith
  have hspeed (t : ℝ) : ‖deriv γ t‖ ^ 2 = ‖deriv γ 0‖ ^ 2 := by
    refine is_const_of_deriv_eq_zero (fun s => (h2 s).norm_sq.differentiableAt) (fun s => ?_) t 0
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hgeo s)
    rw [(h2 s).norm_sq.deriv, ← hc, inner_smul_right, real_inner_comm, htan, mul_zero, mul_zero]
  obtain ⟨a, ha⟩ : ∃ a, a = ‖deriv γ 0‖ / R := ⟨_, rfl⟩
  have ha_pos : 0 < a := ha ▸ div_pos (norm_pos_iff.mpr hv0) hR
  have hacc (t : ℝ) : deriv (deriv γ) t = (-(a ^ 2)) • γ t := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hgeo t)
    have h := ((h1 t).inner ℝ (h2 t)).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (.of_forall htan))
    rw [← hc, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm,
      hspeed] at h
    rw [← hc, show c = -(a ^ 2) by rw [ha]; field_simp; linarith]
  obtain ⟨hw_norm, hw_smul⟩ := norm_rescale_and_smul_rescale hR hv0
  refine ⟨a, _, ha, rfl, ha_pos, hw_norm, by rw [inner_smul_right, htan, mul_zero], fun t => ?_⟩
  -- Rotating the pair `(a • γ s, γ' s)` back by the angle `a * s` gives two constant vectors.
  have hmul (s : ℝ) : HasDerivAt (fun s : ℝ => a * s) a s := hasDerivAt_const_mul a
  have hP (s : ℝ) : HasDerivAt
      (fun s => Real.cos (a * s) • a • γ s - Real.sin (a * s) • deriv γ s) 0 s :=
    (((hmul s).cos.smul ((h1 s).const_smul a)).sub ((hmul s).sin.smul (h2 s))).congr_deriv
      (by rw [hacc, Pi.smul_apply]; module)
  have hQ (s : ℝ) : HasDerivAt
      (fun s => Real.sin (a * s) • a • γ s + Real.cos (a * s) • deriv γ s) 0 s :=
    (((hmul s).sin.smul ((h1 s).const_smul a)).add ((hmul s).cos.smul (h2 s))).congr_deriv
      (by rw [hacc, Pi.smul_apply]; module)
  have hP0 := is_const_of_deriv_eq_zero (fun s => (hP s).differentiableAt)
    (fun s => (hP s).deriv) t 0
  have hQ0 := is_const_of_deriv_eq_zero (fun s => (hQ s).differentiableAt)
    (fun s => (hQ s).deriv) t 0
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, sub_zero,
    zero_add] at hP0 hQ0
  rw [← ha] at hw_smul
  apply smul_right_injective _ ha_pos.ne'
  simp only [greatCircleCurve]
  linear_combination (norm := module) Real.cos (a * t) • hP0 + Real.sin (a * t) • hQ0 -
    Real.sin (a * t) • hw_smul - Real.cos_sq_add_sin_sq (a * t) • (a • γ t)

/-- For `R > 0`, if `p` and `w` are orthogonal of norm `R` and `a ≠ 0`, the image of
`greatCircleCurve p w a` is exactly the great circle cut out by the plane spanned by `p` and `w`. -/
theorem range_greatCircleCurve (hR : 0 < R)
    {p w : EuclideanSpace ℝ (Fin (n + 1))} (hp : ‖p‖ = R) (hw : ‖w‖ = R)
    (horth : inner ℝ p w = 0) {a : ℝ} (ha : a ≠ 0) :
    Set.range (fun t => greatCircleCurve p w a t) =
      greatCircleSet R (Submodule.span ℝ {p, w}) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact greatCircleCurve_mem_greatCircleSet hR hp hw horth a t
  · intro hx
    obtain ⟨hx_sphere, hx_span⟩ := hx
    obtain ⟨α, β, hx_eq⟩ := Submodule.mem_span_pair.mp hx_span
    have hx_norm : ‖x‖ = R := mem_sphere_zero_iff_norm.mp hx_sphere
    have hαβ : α ^ 2 + β ^ 2 = 1 := by
      have h := norm_sq_smul_add_smul hp hw horth α β
      rw [hx_eq, hx_norm] at h
      exact (mul_eq_right₀ (pow_ne_zero 2 hR.ne')).mp h.symm
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff ⟨α, β⟩).mp (by
      rw [Complex.norm_def, Complex.normSq_mk, ← pow_two, ← pow_two, hαβ, Real.sqrt_one])
    refine ⟨θ / a, ?_⟩
    have hcos := congrArg Complex.re hθ
    have hsin := congrArg Complex.im hθ
    rw [Complex.exp_ofReal_mul_I_re] at hcos
    rw [Complex.exp_ofReal_mul_I_im] at hsin
    simp only [greatCircleCurve, mul_div_cancel₀ _ ha, hcos, hsin, hx_eq]

private theorem exists_pair_norm_eq_inner_eq_zero_span_eq
    (hR : 0 < R) (Plane : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (hPlane : Module.finrank ℝ Plane = 2) :
    ∃ p w, p ∈ Plane ∧ w ∈ Plane ∧ ‖p‖ = R ∧ ‖w‖ = R ∧
      inner ℝ p w = 0 ∧ Submodule.span ℝ {p, w} = Plane := by
  let b := (stdOrthonormalBasis ℝ Plane).reindex (finCongr hPlane)
  have hb (i : Fin 2) : ‖(b i : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := b.orthonormal.1 i
  have hb01 : inner ℝ (b 0 : EuclideanSpace ℝ (Fin (n + 1))) (b 1) = 0 :=
    b.orthonormal.2 zero_ne_one
  refine ⟨R • (b 0 : EuclideanSpace ℝ (Fin (n + 1))), R • (b 1 : EuclideanSpace ℝ (Fin (n + 1))),
    Plane.smul_mem R (b 0).2, Plane.smul_mem R (b 1).2, ?_, ?_, ?_, le_antisymm ?_ fun x hx => ?_⟩
  · rw [norm_smul, hb, Real.norm_of_nonneg hR.le, mul_one]
  · rw [norm_smul, hb, Real.norm_of_nonneg hR.le, mul_one]
  · rw [inner_smul_left, inner_smul_right, hb01, mul_zero, mul_zero]
  · exact Submodule.span_le.mpr (Set.pair_subset (Plane.smul_mem R (b 0).2)
      (Plane.smul_mem R (b 1).2))
  · have h := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
    rw [Fin.sum_univ_two] at h
    refine Submodule.mem_span_pair.mpr ⟨b.repr ⟨x, hx⟩ 0 / R, b.repr ⟨x, hx⟩ 1 / R, ?_⟩
    rw [smul_smul, smul_smul, div_mul_cancel₀ _ hR.ne', div_mul_cancel₀ _ hR.ne']
    exact h

/-- **Every great circle is traced by a great-circle curve.** For `R > 0` and a plane `P`, there are
orthogonal `p, w ∈ P` of norm `R` and a speed `a > 0` with `span ℝ {p, w} = P` and the image of
`greatCircleCurve p w a` equal to `greatCircleSet R P`. -/
theorem exists_greatCircleCurve_range_eq (hR : 0 < R)
    (Plane : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (hPlane : Module.finrank ℝ Plane = 2) :
    ∃ p w a, 0 < a ∧ p ∈ Plane ∧ w ∈ Plane ∧ ‖p‖ = R ∧ ‖w‖ = R ∧
      inner ℝ p w = 0 ∧ Submodule.span ℝ {p, w} = Plane ∧
      Set.range (fun t => greatCircleCurve p w a t) =
        greatCircleSet R Plane := by
  obtain ⟨p, w, hp_mem, hw_mem, hp, hw, horth, hspan⟩ :=
    exists_pair_norm_eq_inner_eq_zero_span_eq hR Plane hPlane
  have ha_pos : (0 : ℝ) < 1 / R := by positivity
  refine ⟨p, w, 1 / R, ha_pos, hp_mem, hw_mem, hp, hw, horth, hspan, ?_⟩
  rw [range_greatCircleCurve hR hp hw horth
    (ne_of_gt ha_pos), hspan]

end MathlibExt.Geometry.SphereGreatCircles
