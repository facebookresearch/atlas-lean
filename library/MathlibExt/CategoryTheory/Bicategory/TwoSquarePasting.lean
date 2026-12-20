/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe uX vX wX uA vA wA uB vB wB uC vC wC uD vD wD uY vY wY uE vE wE
open CategoryTheory
open scoped Bicategory

namespace CategoryTheory.Bicategory.TwoSquarePasting

variable {M : Type uX} [Bicategory.{wX, vX} M]
  {x₀ x₁ x₂ y₀ y₁ y₂ : M}
  (v₀ : x₀ ⟶ y₀) (v₁ : x₁ ⟶ y₁) (v₂ : x₂ ⟶ y₂)
  (p : x₀ ⟶ x₁) (q : x₁ ⟶ x₂) (p' : y₀ ⟶ y₁) (q' : y₁ ⟶ y₂)
  (s₁ : v₀ ≫ p' ⟶ p ≫ v₁) (s₂ : v₁ ≫ q' ⟶ q ≫ v₂)

/-- Both arbitrary original squares retain the same full flexible paste and its outside identity caps. -/
theorem rightAssociated :
    (α_ v₀ p' q').inv ≫ s₁ ▷ q' ≫ (α_ p v₁ q').hom ≫
      p ◁ s₂ ≫ (α_ p q v₂).inv =
    𝟙 (v₀ ≫ p' ≫ q') ⊗≫ s₁ ▷ q' ⊗≫ p ◁ s₂ ⊗≫ 𝟙 ((p ≫ q) ≫ v₂) := by
  dsimp [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans, Iso.symm,
    Iso.refl, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- Both proved full component records and square records preserve the entire original two-square paste. -/
theorem replaceBoth (p₀ : x₀ ⟶ x₁) (q₀ : x₁ ⟶ x₂) (p₀' : y₀ ⟶ y₁) (q₀' : y₁ ⟶ y₂)
    (hp : p₀ = p) (hq : q₀ = q) (hp' : p₀' = p') (hq' : q₀' = q')
    (s₁₀ : v₀ ≫ p₀' ⟶ p₀ ≫ v₁) (s₂₀ : v₁ ≫ q₀' ⟶ q₀ ≫ v₂)
    (hs₁ : HEq s₁₀ s₁) (hs₂ : HEq s₂₀ s₂) :
    HEq ((α_ v₀ p₀' q₀').inv ≫ s₁₀ ▷ q₀' ≫ (α_ p₀ v₁ q₀').hom ≫
      p₀ ◁ s₂₀ ≫ (α_ p₀ q₀ v₂).inv)
    ((α_ v₀ p' q').inv ≫ s₁ ▷ q' ≫ (α_ p v₁ q').hom ≫
      p ◁ s₂ ≫ (α_ p q v₂).inv) := by
  cases hp
  cases hq
  cases hp'
  cases hq'
  have h₁ : s₁₀ = s₁ := eq_of_heq hs₁
  have h₂ : s₂₀ = s₂ := eq_of_heq hs₂
  cases h₁
  cases h₂
  rfl

end CategoryTheory.Bicategory.TwoSquarePasting
