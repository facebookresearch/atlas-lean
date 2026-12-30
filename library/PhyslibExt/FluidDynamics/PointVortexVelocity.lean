/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.FluidDynamics.IdealAirfoilModels
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar velocity of a point vortex

A signed circulation produces a tangential velocity that decays at infinity.

## i. Overview

In an incompressible liquid filling the plane, model a thin straight filament normal to the
plane by its intersection point $q$. The field is defined away from $q$. Positive circulation
corresponds to counterclockwise motion. The squared distance is the sum of two squares, not
the square of the product-space norm on pairs.

## ii. Key results

- `FluidDynamics.PointVortex.velocity` gives the two components.
- `FluidDynamics.PointVortex.velocity_eq_circulation` relates them to the circulation terms
  of the cylinder flow.
- `FluidDynamics.PointVortex.velocity_identities` gives the quarter-turn, orientation and speed.
- `FluidDynamics.PointVortex.tendsto_velocity` proves decay at infinity.

## iii. Table of contents

- A. Velocity and circulation
- B. Orientation and speed
- C. Decay at infinity

## iv. References

The references for the velocity convention appear separately under `velocity`.
-/

@[expose] public section

open Filter Topology Real

namespace FluidDynamics.PointVortex

/-! ## A. Velocity and circulation -/

/-- Velocity at $p$ due to a point vortex at $q$ in an unbounded incompressible liquid.
For signed circulation $\kappa\ne0$ and displacement $(x,y)=p-q\ne0$, the velocity is
$\kappa(-y,x)/(2\pi(x^2+y^2))$. Positive circulation is counterclockwise. The two proof
arguments restrict the physical domain and do not enter the component arithmetic.

Source: [H. Lamb, *Hydrodynamics* (6th ed. (1932), Dover printing (1945), Ch. VII, Art. 145,
pp. 202–203 (strength); Art. 154, (3)–(7) and the following filament formula, p. 219; Art. 155,
example 1, p. 220)][lamb1932hydrodynamics] (not read; unverified).

Source: [D. Tong, *Fluid Mechanics* (University of Cambridge lecture notes, PDF dated 10 June 2026,
§2.2, (2.16) and the unnumbered circulation and vorticity formulas, pp. 23–24)][tong2026fluids]
(not read; unverified). -/
noncomputable def velocity (κ : ℝ) (_hκ : κ ≠ 0) (p q : ℝ × ℝ) (_hpq : p ≠ q) : ℝ × ℝ :=
  let x := p.1 - q.1
  let y := p.2 - q.2
  let a := κ / (2 * π * (x ^ 2 + y ^ 2))
  (-a * y, a * x)

variable {κ : ℝ} (hκ : κ ≠ 0) {p q : ℝ × ℝ}

/-- For nonzero circulation, in coordinates centered at $q$, the velocity agrees with the formulas
`FluidDynamics.IdealAirfoilModels.CylinderFlow.cylU` and
`FluidDynamics.IdealAirfoilModels.CylinderFlow.cylV` at zero freestream speed for every
radius parameter $a$. This is an algebraic identity away from $q$, not a restriction of the
point vortex to the exterior of a cylinder. -/
lemma velocity_eq_circulation (hpq : p ≠ q) (a : ℝ) :
    let x := p.1 - q.1
    let y := p.2 - q.2
    velocity κ hκ p q hpq = (IdealAirfoilModels.CylinderFlow.cylU 0 a κ x y,
      IdealAirfoilModels.CylinderFlow.cylV 0 a κ x y) := by
  simp [velocity, IdealAirfoilModels.CylinderFlow.cylU, IdealAirfoilModels.CylinderFlow.cylV,
    div_mul_eq_mul_div]

/-! ## B. Orientation and speed -/

/-- For $\kappa\ne0$ and $p\ne q$, the squared radius is positive. The velocity is the scaled
quarter-turn of the displacement, hence perpendicular to it. The signed determinant of the
displacement and velocity is $\kappa/(2\pi)$, positive exactly for positive circulation.
Squared speed is $(\kappa/(2\pi))^2$ divided by squared radius. We derive these identities here. -/
lemma velocity_identities (hpq : p ≠ q) :
    let x := p.1 - q.1
    let y := p.2 - q.2
    let v := velocity κ hκ p q hpq
    0 < x ^ 2 + y ^ 2 ∧ v = (κ / (2 * π * (x ^ 2 + y ^ 2))) • (-y, x) ∧
    x * v.1 + y * v.2 = 0 ∧ x * v.2 - y * v.1 = κ / (2 * π) ∧
    (0 < x * v.2 - y * v.1 ↔ 0 < κ) ∧ v.1 ^ 2 + v.2 ^ 2 = (κ / (2 * π)) ^ 2 / (x ^ 2 + y ^ 2) := by
  intro x y v
  have pos : 0 < x ^ 2 + y ^ 2 := by
    refine lt_of_le_of_ne (add_nonneg (sq_nonneg x) (sq_nonneg y)) ?_
    intro h
    obtain ⟨hx, hy⟩ := sq_add_sq_eq_zero.mp h.symm
    exact hpq (Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy))
  let a := κ / (2 * π * (x ^ 2 + y ^ 2))
  have hv : v = (-a * y, a * x) := rfl
  rw [hv]
  have det : x * (a * x) - y * (-a * y) = κ / (2 * π) := by
    unfold a
    field_simp
    ring
  refine ⟨pos, ?_, by dsimp; ring, det, ?_, ?_⟩
  · ext <;> simp [a]
  · change 0 < x * (a * x) - y * (-a * y) ↔ _
    rw [det, div_pos_iff_of_pos_right (by positivity)]
  · change (-a * y) ^ 2 + (a * x) ^ 2 = _
    unfold a
    field_simp
    ring

/-! ## C. Decay at infinity -/

/-- For fixed nonzero circulation and center $q$, velocity tends to zero along every family
of points distinct from $q$ whose squared Euclidean distance from $q$ tends to infinity.
This follows from `velocity_identities` and `Filter.Tendsto.const_div_atTop`. -/
lemma tendsto_velocity {α : Type*} {l : Filter α} {z : α → ℝ × ℝ} (hz : ∀ i, z i ≠ q)
    (h : Tendsto (fun i => ((z i).1 - q.1) ^ 2 + ((z i).2 - q.2) ^ 2) l atTop) :
    Tendsto (fun i => velocity κ hκ (z i) q (hz i)) l (𝓝 0) := by
  let v := fun i => velocity κ hκ (z i) q (hz i)
  have hs : Tendsto (fun i => (v i).1 ^ 2 + (v i).2 ^ 2) l (𝓝 0) := by
    have he (i) := (velocity_identities hκ (hz i)).2.2.2.2.2
    simpa only [v, he] using h.const_div_atTop ((κ / (2 * π)) ^ 2)
  have ht := hs.sqrt
  rw [Real.sqrt_zero] at ht
  refine squeeze_zero_norm (fun i => ?_) ht
  change ‖v i‖ ≤ √((v i).1 ^ 2 + (v i).2 ^ 2)
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

end FluidDynamics.PointVortex
