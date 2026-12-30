/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.Elasticity.StressStrain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Huber stress components beneath a parabolic indenter

Two dimensionless profiles specify the normal and radial shear components at positive depth.

## i. Overview

A rigid paraboloid makes frictionless normal contact without adhesion with a homogeneous,
isotropic, linearly elastic half-space in the small-slope model. The radial coordinate `r`
measures distance from the load axis. Depth `z` increases into the solid. We order the
cylindrical basis as radial, azimuthal, depth and take compression to be negative.

These are interior profile definitions for `r > 0` and `z > 0`. No boundary values or
existence of an elastic stress field are asserted.

## ii. Key results

* `ContactProfiles.normal` and `ContactProfiles.shear` give the two profiles.
* `ContactProfiles.rules` gives their signs and identifies the corresponding traction entries.

## iii. Table of contents

* A. The parabolic tip and the interior profiles
* B. Signs and traction normalization

## iv. References

The handbook reference for the profiles appears under `ContactProfiles.rules`.
-/

@[expose] public section

noncomputable section

open Real Matrix

namespace ContactProfiles

/-! ## A. The parabolic tip and the interior profiles -/

/-- Positive parameters of the parabolic contact. -/
structure Tip where
  /-- Radius of curvature at the tip. -/
  R : ℝ
  /-- Contact radius. -/
  a : ℝ
  /-- Effective elastic modulus. -/
  E : ℝ
  /-- The curvature radius is positive. -/
  curvature : 0 < R
  /-- The contact radius is positive. -/
  contact : 0 < a
  /-- The effective modulus is positive. -/
  modulus : 0 < E

/-- Height of the rigid paraboloid at distance `r` from the axis. -/
def profile (h : Tip) (r : ℝ) : ℝ := r ^ 2 / (2 * h.R)

/-- The pressure scale used to normalize both traction components. -/
def scale (h : Tip) : ℝ := 4 * h.E * h.a / (3 * π * h.R)

/-- The auxiliary variable, using the positive square-root branch for `r > 0` and `z > 0`. -/
def aux (h : Tip) (r z : ℝ) : ℝ :=
  let b := r ^ 2 + z ^ 2 - h.a ^ 2
  (b + √(b ^ 2 + 4 * h.a ^ 2 * z ^ 2)) / 2

/-- The dimensionless vertical normal profile at positive radius and depth. -/
def normal (h : Tip) (r z : ℝ) : ℝ :=
  let u := aux h r z
  (-(3 / 2 : ℝ)) * (z / √u) ^ 3 * (h.a ^ 2 * u / (u ^ 2 + h.a ^ 2 * z ^ 2))

/-- The dimensionless radial shear profile at positive radius and depth. -/
def shear (h : Tip) (r z : ℝ) : ℝ :=
  let u := aux h r z
  (-(3 / 2 : ℝ)) * (r * z ^ 2 / (u ^ 2 + h.a ^ 2 * z ^ 2)) * (h.a ^ 2 * √u / (u + h.a ^ 2))

/-! ## B. Signs and traction normalization -/

/-- **Huber profiles beneath a parabolic indenter.** For positive curvature radius, contact
radius `a`, and effective modulus, take `r > 0` and `z > 0`. The pressure scale, paraboloid
height, and auxiliary root `u` are positive. The root satisfies `u² - (r² + z² - a²)u = a²z²`.
The denominators `√u`, `u² + a²z²`, and `u + a²` are positive, and both profiles are negative.

In the radial, azimuthal, depth basis, `Elasticity.traction` on the increasing-depth normal
has normalized depth and radial components equal to `normal` and `shear` exactly when the
entries `(2,2)` and `(0,2)` of the matrix are those profiles times the pressure scale.
This is a component convention, not an existence theorem for the elasticity equations.
The algebraic checks here use `Real.lt_sqrt_of_sq_lt`, `Real.sq_sqrt`, `Real.sqrt_pos`,
`Matrix.mulVec_single_one`, `Matrix.col_apply` and `div_eq_iff`.

Source: [V. L. Popov, M. Heß and E. Willert, Handbook of Contact Mechanics: Exact Solutions
of Axisymmetric Contact Problems (2019, §2.2, p. 6; §2.5.3, pp. 15–18, (2.28)–(2.33),
especially the last two components of (2.32) and the auxiliary variable in (2.33),
p. 18)][popov2019handbook] (not read; unverified). -/
lemma rules (h : Tip) (r z : ℝ) (hr : 0 < r) (hz : 0 < z) :
    let u := aux h r z
    0 < scale h ∧ 0 < profile h r ∧ 0 < u ∧
    u ^ 2 - (r ^ 2 + z ^ 2 - h.a ^ 2) * u = h.a ^ 2 * z ^ 2 ∧
    0 < √u ∧ 0 < u ^ 2 + h.a ^ 2 * z ^ 2 ∧ 0 < u + h.a ^ 2 ∧
    normal h r z < 0 ∧ shear h r z < 0 ∧
    ∀ σ : Matrix (Fin 3) (Fin 3) ℝ,
      (Elasticity.traction σ (Pi.single 2 1) 2 / scale h = normal h r z ∧
        Elasticity.traction σ (Pi.single 2 1) 0 / scale h = shear h r z) ↔
      σ 2 2 = normal h r z * scale h ∧ σ 0 2 = shear h r z * scale h := by
  have ha := h.contact
  have hE := h.modulus
  have hR := h.curvature
  have hs : 0 < scale h := by unfold scale; positivity
  let b := r ^ 2 + z ^ 2 - h.a ^ 2
  have inc : b ^ 2 < b ^ 2 + 4 * h.a ^ 2 * z ^ 2 := lt_add_of_pos_right _ (by positivity)
  have hu : 0 < aux h r z := by
    have hlt := lt_sqrt_of_sq_lt (show (-b) ^ 2 < b ^ 2 + 4 * h.a ^ 2 * z ^ 2 by simpa using inc)
    exact div_pos (by rw [add_comm]; exact neg_lt_iff_pos_add.mp hlt) zero_lt_two
  refine ⟨hs, by unfold profile; positivity, hu, ?_, sqrt_pos.mpr hu, by positivity,
    by positivity, ?_, ?_, ?_⟩
  · have hsq := sq_sqrt ((sq_nonneg b).trans inc.le)
    dsimp only [aux]
    unfold b at hsq
    linear_combination hsq / 4
  · dsimp only [normal]
    rw [neg_mul, neg_mul]
    exact neg_neg_of_pos (by positivity)
  · dsimp only [shear]
    rw [neg_mul, neg_mul]
    exact neg_neg_of_pos (by positivity)
  · intro σ
    simp only [Elasticity.traction, mulVec_single_one, col_apply, div_eq_iff hs.ne']

end ContactProfiles
