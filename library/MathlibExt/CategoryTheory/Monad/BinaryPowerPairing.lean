/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Monad.Coresolution

/-! # Pairings on the powers of a monad -/

@[expose] public section
noncomputable section
set_option autoImplicit false
universe uC vC
open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Monad

/-- The pairing `τ (Sⁿ A) (Sⁿ B) ⟶ Sⁿ (τ A B)` on the `n`-th power of a monad `S` obtained by
iterating a pairing `m : τ (S A) (S B) ⟶ S (τ A B)`. For `n = 0` it is the identity. -/
def binaryPowerPairing {C : Type uC} [Category.{vC} C] (S : Monad C)
    (τ : C → C → C) (m : ∀ A B, τ (S.obj A) (S.obj B) ⟶ S.obj (τ A B)) :
    (n : ℕ) → (A B : C) →
      τ ((monadPow S n).obj A) ((monadPow S n).obj B) ⟶ (monadPow S n).obj (τ A B)
  | 0, A, B => 𝟙 (τ A B)
  | n + 1, A, B => binaryPowerPairing S τ m n (S.obj A) (S.obj B) ≫
      (monadPow S n).map (m A B)

set_option backward.isDefEq.respectTransparency.types false in
/-- If the pairing `m` is natural with respect to `τmap`, then so is the iterated pairing
`binaryPowerPairing S τ m n` for every `n`. -/
theorem binaryPowerPairing_naturality {C : Type uC} [Category.{vC} C]
    (S : Monad C) (τ : C → C → C)
    (τmap : ∀ {A B A' B' : C}, (A ⟶ A') → (B ⟶ B') → (τ A B ⟶ τ A' B'))
    (m : ∀ A B, τ (S.obj A) (S.obj B) ⟶ S.obj (τ A B))
    (hm : ∀ {A B A' B' : C} (f : A ⟶ A') (g : B ⟶ B'),
      τmap (S.map f) (S.map g) ≫ m A' B' = m A B ≫ S.map (τmap f g))
    (n : ℕ) {A B A' B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    τmap ((monadPow S n).map f) ((monadPow S n).map g) ≫ binaryPowerPairing S τ m n A' B' =
      binaryPowerPairing S τ m n A B ≫ (monadPow S n).map (τmap f g) := by
  induction n generalizing A B A' B' with
  | zero =>
      change τmap f g ≫ 𝟙 _ = 𝟙 _ ≫ τmap f g
      simp only [Category.comp_id, Category.id_comp]
  | succ n ih =>
      change τmap ((monadPow S n).map (S.map f)) ((monadPow S n).map (S.map g)) ≫
          (binaryPowerPairing S τ m n (S.obj A') (S.obj B') ≫ (monadPow S n).map (m A' B')) =
        (binaryPowerPairing S τ m n (S.obj A) (S.obj B) ≫ (monadPow S n).map (m A B)) ≫
          (monadPow S n).map (S.map (τmap f g))
      rw [← Category.assoc, ih (S.map f) (S.map g), Category.assoc,
        ← Functor.map_comp, hm f g, Functor.map_comp, ← Category.assoc]

end CategoryTheory.Monad
