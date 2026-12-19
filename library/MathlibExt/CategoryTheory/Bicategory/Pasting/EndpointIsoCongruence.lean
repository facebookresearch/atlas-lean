/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-
Author: @toskua
-/

module

public import MathlibExt.CategoryTheory.Bicategory.Pasting.Naturality

/-!
# Whole two-factor Iso pasting at proved component endpoints

The four actual component equalities and the two complete factor Isos
retain the entire binary paste, including its chosen inverse direction.
-/

@[expose] public section

namespace CategoryTheory.Bicategory

open Category

universe w v u wB vB uB

/-- Heterogeneous congruence for two-factor naturality pasting. -/
theorem twoFactorNaturalityIso_heq {B : Type uB} [Bicategory.{wB, vB} B]
    {o₀ o₁ o₂ o₃ o₄ o₅ : B}
    {X X' : o₀ ⟶ o₁} (hX : X = X')
    {A' C' : o₁ ⟶ o₃} (hA' : A' = C')
    {A C : o₀ ⟶ o₂} (hA : A = C)
    {Y Y' : o₂ ⟶ o₃} (hY : Y = Y')
    {B' D' : o₃ ⟶ o₅} (hB' : B' = D')
    {B₀ D₀ : o₂ ⟶ o₄} (hB₀ : B₀ = D₀)
    {Z Z' : o₄ ⟶ o₅} (hZ : Z = Z')
    {nA : X ≫ A' ≅ A ≫ Y} {mA : X' ≫ C' ≅ C ≫ Y'}
    (hA_heq : HEq nA mA)
    {nB : Y ≫ B' ≅ B₀ ≫ Z} {mB : Y' ≫ D' ≅ D₀ ≫ Z'}
    (hB_heq : HEq nB mB) :
    HEq (Bicategory.twoFactorNaturalityIso nA nB)
      (Bicategory.twoFactorNaturalityIso mA mB) := by
  subst hX
  subst hA'
  subst hA
  subst hY
  subst hB'
  subst hB₀
  subst hZ
  cases hA_heq
  cases hB_heq
  rfl


/-- The full binary Iso retains four component equalities and both original factor Isos. -/
theorem twoFactorNaturalityIso_heq_of_factor_eqs
    {D : Type u} [Bicategory.{w, v} D] {o₀ o₁ o₂ o₃ o₄ o₅ : D}
    {X : o₀ ⟶ o₁} {Y : o₂ ⟶ o₃} {Z : o₄ ⟶ o₅}
    {p₀ q₀ : o₀ ⟶ o₂} {p₁ q₁ : o₁ ⟶ o₃}
    {r₀ s₀ : o₂ ⟶ o₄} {r₁ s₁ : o₃ ⟶ o₅}
    (hp₀ : p₀ = q₀) (hp₁ : p₁ = q₁) (hr₀ : r₀ = s₀) (hr₁ : r₁ = s₁)
    (n₁ : X ≫ p₁ ≅ p₀ ≫ Y) (n₂ : Y ≫ r₁ ≅ r₀ ≫ Z)
    (m₁ : X ≫ q₁ ≅ q₀ ≫ Y) (m₂ : Y ≫ s₁ ≅ s₀ ≫ Z)
    (h₁ : HEq n₁ m₁) (h₂ : HEq n₂ m₂) :
    HEq (twoFactorNaturalityIso n₁ n₂) (twoFactorNaturalityIso m₁ m₂) := by
  exact twoFactorNaturalityIso_heq rfl hp₁ hp₀ rfl hr₁ hr₀ rfl h₁ h₂

end CategoryTheory.Bicategory
