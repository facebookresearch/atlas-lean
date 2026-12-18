/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# Three-square pasting with the original flexible composition caps

The ordinary right-associated vertical-composition formula and the
three-square formula with explicit outside identity caps are equal in an
arbitrary bicategory. The three supplied squares need not be invertible.
This is only bicategorical reassociation of the same squares, with no
monoidal unit or associator coherence cell assumed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
universe u v w

open CategoryTheory Bicategory
open scoped Bicategory

namespace CategoryTheory.Bicategory.ThreeSquarePasting

variable {M : Type u} [Bicategory.{w, v} M]
  {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : M}
  (v₀ : x₀ ⟶ y₀) (v₁ : x₁ ⟶ y₁) (v₂ : x₂ ⟶ y₂) (v₃ : x₃ ⟶ y₃)
  (p : x₀ ⟶ x₁) (q : x₁ ⟶ x₂) (r : x₂ ⟶ x₃)
  (p' : y₀ ⟶ y₁) (q' : y₁ ⟶ y₂) (r' : y₂ ⟶ y₃)
  (s₁ : v₀ ≫ p' ⟶ p ≫ v₁) (s₂ : v₁ ≫ q' ⟶ q ≫ v₂)
  (s₃ : v₂ ≫ r' ⟶ r ≫ v₃)

/-- The same three squares give the exact flexible paste used by original monoidal word naturalities. -/
theorem rightAssociated :
    (α_ v₀ p' (q' ≫ r')).inv ≫ s₁ ▷ (q' ≫ r') ≫
      (α_ p v₁ (q' ≫ r')).hom ≫
        p ◁ ((α_ v₁ q' r').inv ≫ s₂ ▷ r' ≫ (α_ q v₂ r').hom ≫
          q ◁ s₃ ≫ (α_ q r v₃).inv) ≫ (α_ p (q ≫ r) v₃).inv =
    (𝟙 (v₀ ≫ p' ≫ q' ≫ r')) ⊗≫ s₁ ▷ (q' ≫ r') ⊗≫
      p ◁ (s₂ ▷ r') ⊗≫ (p ≫ q) ◁ s₃ ⊗≫ 𝟙 ((p ≫ q ≫ r) ≫ v₃) := by
  dsimp [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans, Iso.symm,
    Iso.refl, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- Replacing the middle components after their actual equalities preserves the entire same-square paste
heterogeneously. -/
theorem middleReplacement (q₀ : x₁ ⟶ x₂) (q₀' : y₁ ⟶ y₂)
    (hq : q₀ = q) (hq' : q₀' = q')
    (s₂₀ : v₁ ≫ q₀' ⟶ q₀ ≫ v₂) (hs₂ : HEq s₂₀ s₂) :
    HEq ((α_ v₀ p' (q₀' ≫ r')).inv ≫ s₁ ▷ (q₀' ≫ r') ≫
      (α_ p v₁ (q₀' ≫ r')).hom ≫
        p ◁ ((α_ v₁ q₀' r').inv ≫ s₂₀ ▷ r' ≫ (α_ q₀ v₂ r').hom ≫
          q₀ ◁ s₃ ≫ (α_ q₀ r v₃).inv) ≫ (α_ p (q₀ ≫ r) v₃).inv)
    ((α_ v₀ p' (q' ≫ r')).inv ≫ s₁ ▷ (q' ≫ r') ≫
      (α_ p v₁ (q' ≫ r')).hom ≫
        p ◁ ((α_ v₁ q' r').inv ≫ s₂ ▷ r' ≫ (α_ q v₂ r').hom ≫
          q ◁ s₃ ≫ (α_ q r v₃).inv) ≫ (α_ p (q ≫ r) v₃).inv) := by
  cases hq
  cases hq'
  have hs : s₂₀ = s₂ := eq_of_heq hs₂
  cases hs
  rfl

end CategoryTheory.Bicategory.ThreeSquarePasting
