/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Polarization
import Mathlib.Tactic.Module

/-!
# Adjoints of the grading derivatives

The flat Hermitian form is constant, so taking a derivative of the adjoint relation
interchanges the two Wirtinger directions. Switching to the positive metric costs
a minus sign for every degree `-1` operator, including the second pure derivative.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

local notation "dz" => wirtinger (-Complex.I)
local notation "db" => wirtinger Complex.I

/-- Conjugation interchanges the two Wirtinger derivatives at real differentiability
points, by the chain rule for `Complex.conjCLE`. -/
theorem wirtinger_star {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (a : ℂ) :
    wirtinger a (fun t => star (f t)) z = star (wirtinger (star a) f z) := by
  have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  have eq (v : ℂ) : fderiv ℝ (fun t => star (f t)) z v = star (fderiv ℝ f z v) := by
    change fderiv ℝ (fun t => star (f t)) z = _ at h
    rw [h]
    rfl
  simp only [wirtinger, eq]
  simp

variable {V : ModuleCat.{0} ℚ} {C : RationalComplexification V}
  {r : ℕ} {e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)} {w : ℤ}
  (H : PolarizedPeriodVariation C e w)

local notation "E" => EuclideanSpace ℂ (Fin r)

variable {z : ℂ} {p q : ℤ} {x y : EuclideanSpace ℂ (Fin r)}

/-- Self-adjointness of the grading for the flat Hermitian form follows from
`diagonal_symmetric` on the upper half-plane. -/
theorem grading_symmetric (hz : 0 < z.im) (x y : E) :
    flatForm H (grading H z x) y = flatForm H x (grading H z y) :=
  diagonal_symmetric H hz (c := fun p => (p : ℂ)) (fun _ => by simp) _ _

private theorem derivative_pair (a : ℂ) {A : ℂ → E →L[ℂ] E}
    (da : DifferentiableAt ℝ A z) (x y : E) :
    wirtinger a (fun t => flatForm H x (A t y)) z = flatForm H x (wirtinger a A z y) := by
  let F := (flatForm H x).toContinuousLinearMap
  let ev := ContinuousLinearMap.apply ℂ E y
  exact wirtinger_linear _ (F.comp ev) da

/-- Differentiation of an adjoint pair for the fixed flat form. Both operator
families are real differentiable at `z` and adjoint in a neighborhood. -/
theorem derivative_adjoint {A B : ℂ → E →L[ℂ] E}
    (da : DifferentiableAt ℝ A z) (db' : DifferentiableAt ℝ B z)
    (h : ∀ᶠ t in nhds z, ∀ x y : E, flatForm H (A t x) y = flatForm H x (B t y))
    (x y : E) : flatForm H (dz A z x) y = flatForm H x (db B z y) := by
  have he : Filter.EventuallyEq (nhds z) (fun t => star (flatForm H y (A t x)))
      (fun t => flatForm H x (B t y)) :=
    h.mono fun t ht => (flatForm_star H _ _).trans (ht x y)
  let ev := ContinuousLinearMap.apply ℂ E x
  have hf : DifferentiableAt ℝ (fun t => flatForm H y (A t x)) z :=
    (((flatForm H y).toContinuousLinearMap.comp ev).restrictScalars ℝ).differentiableAt.comp z da
  have hh := wirtinger_congr Complex.I he
  rw [wirtinger_star hf, show star Complex.I = -Complex.I by simp, derivative_pair H _ da,
    flatForm_star H, derivative_pair H _ db'] at hh
  exact hh

/-- The lowering and raising derivatives and the corresponding pure second derivatives
are adjoint pairs for the flat form on the upper half-plane. -/
theorem grading_adjoint (hz : 0 < z.im) (x y : E) :
    flatForm H (dz (grading H) z x) y = flatForm H x (db (grading H) z y) ∧
    flatForm H (dz (dz (grading H)) z x) y = flatForm H x (db (db (grading H)) z y) := by
  have first (t : ℂ) (ht : 0 < t.im) :
      ∀ u v : E, flatForm H (dz (grading H) t u) v = flatForm H u (db (grading H) t v) := by
    have d := (grading_horizontal H ht).grading.differentiableAt (by decide)
    apply derivative_adjoint H d d
    filter_upwards [Complex.continuous_im.continuousAt.eventually
      (lt_mem_nhds ht)] with w hw using grading_symmetric H hw
  refine ⟨first z hz x y, derivative_adjoint H
    ((grading_horizontal H hz).lower.differentiableAt (by decide))
    ((grading_horizontal H hz).raise.differentiableAt (by decide)) ?_ x y⟩
  filter_upwards [Complex.continuous_im.continuousAt.eventually
    (lt_mem_nhds hz)] with w hw using first w hw

private theorem adjacent_pair (hz : 0 < z.im) {A : E →L[ℂ] E}
    (hA : A * grading H z - grading H z * A = A)
    (hx : x ∈ piece H p z) (hy : y ∈ piece H q z) (hne : flatForm H (A x) y ≠ 0) :
    p = q + 1 := by
  have h := congrArg (fun B : E →L[ℂ] E => flatForm H (B x) y) hA
  have act {i : ℤ} {u : E} (hu : u ∈ piece H i z) : grading H z u = (i : ℂ) • u :=
    diagonal_action H hz hu _
  rw [sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, act hx, map_smul, map_sub,
    LinearMap.sub_apply, grading_symmetric H hz, act hy, map_smulₛₗ, LinearMap.smul_apply,
    map_smul, smul_eq_mul, smul_eq_mul, starRingEnd_apply, star_intCast] at h
  have he : (p : ℂ) = (q : ℂ) + 1 := by
    apply mul_right_cancel₀ hne
    linear_combination h
  exact_mod_cast he

/-- Passing to the Hodge metric negates the adjoint of a degree `-1` map at an
upper half-plane point. The hypothesis gives its adjoint for the flat form. -/
theorem metric_lower_adjoint (hz : 0 < z.im) {A B : E →L[ℂ] E}
    (hA : A * grading H z - grading H z * A = A)
    (h : ∀ x y, flatForm H (A x) y = flatForm H x (B y)) (x y : E) :
    metricForm H z (A x) y = -metricForm H z x (B y) := by
  rw [← sum_components H hz x, ← sum_components H hz y]
  simp only [map_sum, LinearMap.sum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  have hx := component_mem H hz p x
  have hy := component_mem H hz q y
  generalize component H p z x = u at hx ⊢
  generalize component H q z y = v at hy ⊢
  change flatForm H (A u) (parity H z v) = -flatForm H u (parity H z (B v))
  unfold parity
  rw [← diagonal_symmetric H hz (c := fun i => (-1 : ℂ) ^ i) (fun _ => by simp) u,
    diagonal_action H hz hx, diagonal_action H hz hy, map_smul, map_smulₛₗ, LinearMap.smul_apply,
    ← h]
  by_cases he : flatForm H (A u) v = 0
  · simp [he]
  have hadj := adjacent_pair H hz hA hx hy he
  simp [hadj, zpow_add₀ (by simp : (-1 : ℂ) ≠ 0)]

/-- The grading is self-adjoint for the Hodge metric on the upper half-plane. -/
theorem metric_grading (hz : 0 < z.im) (x y : E) :
    metricForm H z (grading H z x) y = metricForm H z x (grading H z y) := by
  have comm : grading H z * parity H z = parity H z * grading H z := by
    apply ext_pieces H hz
    intro p v hv
    unfold grading parity
    rw [mul_apply_eq_comp, mul_apply_eq_comp, diagonal_action H hz hv,
      diagonal_action H hz hv, map_smul, map_smul, diagonal_action H hz hv,
      diagonal_action H hz hv, smul_comm]
  change flatForm H (grading H z x) (parity H z y) = flatForm H x (parity H z (grading H z y))
  rw [grading_symmetric H hz]
  exact congrArg (fun A : E →L[ℂ] E => flatForm H x (A y)) comm

/-- On the upper half-plane the antiholomorphic derivative and pure antiholomorphic
second derivative of the grading are the negative Hodge adjoints of the corresponding
holomorphic derivatives. -/
theorem metric_derivatives (hz : 0 < z.im) (x y : E) :
    metricForm H z (dz (grading H) z x) y = -metricForm H z x (db (grading H) z y) ∧
    metricForm H z (dz (dz (grading H)) z x) y =
      -metricForm H z x (db (db (grading H)) z y) := by
  have hh : ∀ᶠ t in nhds z, HorizontalAt (grading H) (dz (grading H)) (db (grading H)) t := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually
      (lt_mem_nhds hz)] with t ht using grading_horizontal H ht
  exact ⟨metric_lower_adjoint H hz hh.self_of_nhds.down
    (fun u v => (grading_adjoint H hz u v).1) x y,
    metric_lower_adjoint H hz (horizontal_lower hh) (fun u v => (grading_adjoint H hz u v).2) x y⟩

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
