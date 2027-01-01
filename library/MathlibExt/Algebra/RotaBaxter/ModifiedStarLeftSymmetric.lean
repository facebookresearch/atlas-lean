/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Tactic.Abel

/-!
# A left-symmetric product from a modified Rota–Baxter operator

Let `R` be an additive endomorphism of a (not necessarily unital) ring satisfying
`R x R y + R (x y) = R (R x y + x R y)`. Then `x ⋆ y = R x y - y R x - x y` is left-symmetric
(pre-Lie): its associator is symmetric in the first two arguments.

## Main declarations

* `AddMonoidHom.leftSymmetric_of_modifiedRotaBaxter`
-/

@[expose] public section

namespace AddMonoidHom

/-- In a non-unital ring, for an additive `R` with `R x * R y + R (x * y) = R (R x * y + x * R y)`,
the product `x ⋆ y = R x * y - y * R x - x * y` satisfies
`(x ⋆ y) ⋆ z - x ⋆ (y ⋆ z) = (y ⋆ x) ⋆ z - y ⋆ (x ⋆ z)`. No unit is needed; the unital case is a
special case. -/
theorem leftSymmetric_of_modifiedRotaBaxter {A : Type*} [NonUnitalRing A] (R : A →+ A)
    (hR : ∀ x y : A, R x * R y + R (x * y) = R (R x * y + x * R y)) :
    let star : A → A → A := fun x y => R x * y - y * R x - x * y
    ∀ x y z : A,
      star (star x y) z - star x (star y z) =
        star (star y x) z - star y (star x z) := by
  intro star x y z
  have hRB : ∀ a b : A, R a * R b = R (R a * b) + R (a * R b) - R (a * b) := by
    intro a b
    have h := hR a b
    rw [map_add] at h
    have key : R a * R b = R a * R b + R (a * b) - R (a * b) := (add_sub_cancel_right _ _).symm
    rw [h] at key
    exact key
  have hxy := hRB x y
  have hyx := hRB y x
  simp only [star]
  simp only [map_sub]
  simp only [sub_mul, mul_sub]
  rw [show R x * (R y * z) = (R (R x * y) + R (x * R y) - R (x * y)) * z from by
    rw [← mul_assoc, hxy]]
  rw [show z * R y * R x = z * (R (R y * x) + R (y * R x) - R (y * x)) from by
    rw [mul_assoc, hyx]]
  rw [show R y * (R x * z) = (R (R y * x) + R (y * R x) - R (y * x)) * z from by
    rw [← mul_assoc, hyx]]
  rw [show z * R x * R y = z * (R (R x * y) + R (x * R y) - R (x * y)) from by
    rw [mul_assoc, hxy]]
  simp only [sub_mul, mul_sub, add_mul, mul_add]
  simp only [← mul_assoc]
  abel

end AddMonoidHom
