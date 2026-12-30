/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicQuintic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Algebra.Polynomial.Roots

/-!
# A Weierstrass equation for the common cubic

Over a field the scaling `X = -a*x`, `Y = a*y` is invertible when `a ≠ 0`. Over every infinite
field, in any characteristic, one can choose `a ≠ 0` with smooth model and nonzero `c₄,c₆`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open WeierstrassCurve

variable {R : Type} [CommRing R]

/-- A Weierstrass model of the cubic for a nonzero parameter. -/
def model (a : R) : WeierstrassCurve R := ⟨1 + a, a, a ^ 2, 0, 0⟩

/-- Scaling the two affine coordinates gives the Weierstrass equation. -/
theorem model_eq (a x y : R) :
    let X := -a * x
    let Y := a * y
    Y ^ 2 + (model a).a₁ * X * Y + (model a).a₃ * Y -
      (X ^ 3 + (model a).a₂ * X ^ 2 + (model a).a₄ * X + (model a).a₆) =
    a ^ 2 * cubic a x y := by
  dsimp [model, cubic]
  ring

/-- The discriminant of the Weierstrass model. -/
theorem model_discriminant (a : R) : (model a).Δ = a ^ 5 * (a ^ 2 - 11 * a - 1) := by
  dsimp [model, Δ, b₂, b₄, b₆, b₈]
  ring

/-- Every infinite field has a nonzero parameter with smooth model and nonzero `c₄` and `c₆`. -/
theorem exists_model (k : Type) [Field k] [Infinite k] :
    ∃ a : k, a ≠ 0 ∧ (model a).IsElliptic ∧ (model a).c₄ ≠ 0 ∧ (model a).c₆ ≠ 0 := by
  let P : Polynomial k := (Polynomial.X ^ 2 - 11 * Polynomial.X - 1) *
    (model Polynomial.X).c₄ * (model Polynomial.X).c₆
  have hP : P ≠ 0 := by
    intro h
    have h₀ := congrArg (Polynomial.eval 0) h
    simp [P, c₄, c₆, b₂, b₄, b₆, model] at h₀
  have hex : ∃ a : k, (Polynomial.X * P).eval a ≠ 0 := by
    by_contra! h
    exact (mul_ne_zero Polynomial.X_ne_zero hP) (Polynomial.funext (by simpa using h))
  obtain ⟨a, ha⟩ := hex
  have he : (Polynomial.X * P).eval a =
      a * ((a ^ 2 - 11 * a - 1) * (model a).c₄ * (model a).c₆) := by
    simp [P, c₄, c₆, b₂, b₄, b₆, model]
  rw [he, mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff] at ha
  refine ⟨a, ha.1, ⟨isUnit_iff_ne_zero.mpr ?_⟩, ha.2.1.2, ha.2.2⟩
  rw [model_discriminant]
  exact mul_ne_zero (pow_ne_zero _ ha.1) ha.2.1.1

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
