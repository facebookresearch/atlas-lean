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
# Tridendriform identities from a Rota–Baxter operator

Let `R` be an additive endomorphism of a (not necessarily unital) ring satisfying
`R x R y - R (x y) = R (R x y + x R y)` (a Rota–Baxter-type identity). Then `a ≺ b = a R b`,
`a ≻ b = R a b` and the product satisfy the tridendriform axioms, and
`a ⋆ b = a R b + R a b + a b` is associative.

## Main declarations

* `AddMonoidHom.tridendriform_of_rotaBaxter`
-/

@[expose] public section

namespace AddMonoidHom

/-- In a non-unital ring, for an additive `R` with `R x * R y - R (x * y) = R (R x * y + x * R y)`,
the operations `a ≺ b = a * R b`, `a ≻ b = R a * b` and `*` satisfy the seven tridendriform
identities, and `a ⋆ b = a * R b + R a * b + a * b` is associative. No unit is needed; the unital
case is a special case. -/
theorem tridendriform_of_rotaBaxter {A : Type*} [NonUnitalRing A] (R : A →+ A)
  (hRB : ∀ x y : A, R x * R y - R (x * y) = R (R x * y + x * R y)) :
  let prec : A → A → A := fun a b => a * R b
  let succ : A → A → A := fun a b => R a * b
  let star : A → A → A := fun a b => a * R b + R a * b + a * b
  (∀ a b c : A, prec (prec a b) c = prec a (prec b c + succ b c + b * c)) ∧
  (∀ a b c : A, prec (succ a b) c = succ a (prec b c)) ∧
  (∀ a b c : A, succ a (succ b c) = succ (prec a b + succ a b + a * b) c) ∧
  (∀ a b c : A, (prec a b) * c = a * (succ b c)) ∧
  (∀ a b c : A, (succ a b) * c = succ a (b * c)) ∧
  (∀ a b c : A, prec (a * b) c = a * (prec b c)) ∧
  (∀ a b c : A, (a * b) * c = a * (b * c)) ∧
  (∀ a b c : A, star (star a b) c = star a (star b c)) := by
  have key : ∀ x y : A, R x * R y = R (R x * y + x * R y + x * y) := by
    intro x y
    have h := sub_eq_iff_eq_add.mp (hRB x y)
    rw [← map_add R (R x * y + x * R y) (x * y)] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    change a * R b * R c = a * R (b * R c + R b * c + b * c)
    have h := key b c
    conv at h => rhs; rw [show R b * c + b * R c + b * c = b * R c + R b * c + b * c from by abel]
    rw [mul_assoc, h]
  · intro a b c
    change R a * b * R c = R a * (b * R c)
    rw [mul_assoc]
  · intro a b c
    change R a * (R b * c) = R (a * R b + R a * b + a * b) * c
    have h := key a b
    conv at h => rhs; rw [show R a * b + a * R b + a * b = a * R b + R a * b + a * b from by abel]
    rw [← mul_assoc, h]
  · intro a b c
    change a * R b * c = a * (R b * c)
    rw [mul_assoc]
  · intro a b c
    change R a * b * c = R a * (b * c)
    rw [mul_assoc]
  · intro a b c
    change a * b * R c = a * (b * R c)
    rw [mul_assoc]
  · intro a b c
    exact mul_assoc a b c
  · intro a b c
    change (a * R b + R a * b + a * b) * R c + R (a * R b + R a * b + a * b) * c +
        (a * R b + R a * b + a * b) * c =
      a * R (b * R c + R b * c + b * c) + R a * (b * R c + R b * c + b * c) +
        a * (b * R c + R b * c + b * c)
    have h1 : R (a * R b + R a * b + a * b) = R a * R b := by
      have h := key a b
      conv at h => rhs; rw [show R a * b + a * R b + a * b = a * R b + R a * b + a * b from by abel]
      exact h.symm
    have h2 : R (b * R c + R b * c + b * c) = R b * R c := by
      have h := key b c
      conv at h => rhs; rw [show R b * c + b * R c + b * c = b * R c + R b * c + b * c from by abel]
      exact h.symm
    rw [h1, h2]
    simp only [add_mul, mul_add, mul_assoc]
    abel

end AddMonoidHom
