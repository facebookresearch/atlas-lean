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
# Compatibility with unit squares and horizontally pasted naturality squares

The original compatibility equations of Gurski Definition 3.3.8 are
preserved by unit constraints and binary naturality pasting. The binary
proof reuses the existing full three-vertical-cell congruence theorem;
the actual action comparators remain as explicit given isomorphisms.
These lemmas impose no new law on a source tritransformation or its data.
-/

@[expose] public section

namespace CategoryTheory.Bicategory

open Category

universe w v u

variable {C : Type u} [Bicategory.{w, v} C]

/-- Unit-square compatibility follows from the actual hom-bicategory unit naturalities. -/
theorem unit_square_compatibility {x y : C} {p q : x ⟶ y}
    (e : p ≅ q) {a : x ⟶ x} {b : y ⟶ y} (kA : a ≅ 𝟙 x) (kB : b ≅ 𝟙 y) :
    (e.hom ▷ b) ≫
        (whiskerLeftIso q kB ≪≫ ρ_ q ≪≫ (λ_ q).symm ≪≫
          whiskerRightIso kA.symm q).hom =
      (whiskerLeftIso p kB ≪≫ ρ_ p ≪≫ (λ_ p).symm ≪≫
        whiskerRightIso kA.symm p).hom ≫ (a ◁ e.hom) := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  rw [← whisker_exchange_assoc e.hom kB.hom,
    rightUnitor_naturality_assoc e.hom, leftUnitor_inv_naturality_assoc e.hom,
    whisker_exchange kA.inv e.hom]

/-- The compatibility equations of two squares are preserved by their whole binary pasting. -/
theorem pasted_square_compatibility
    {x₀ x₁ y₀ y₁ z₀ z₁ : C}
    {s₀ t₀ : x₀ ⟶ x₁} {s₁ t₁ : y₀ ⟶ y₁} {s₂ t₂ : z₀ ⟶ z₁}
    {a₀ : x₀ ⟶ y₀} {a₁ : y₀ ⟶ z₀} {a : x₀ ⟶ z₀}
    {b₀ : x₁ ⟶ y₁} {b₁ : y₁ ⟶ z₁} {b : x₁ ⟶ z₁}
    (e₀ : s₀ ≅ t₀) (e₁ : s₁ ≅ t₁) (e₂ : s₂ ≅ t₂)
    (kA : a ≅ a₀ ≫ a₁) (kB : b ≅ b₀ ≫ b₁)
    (nS₀ : s₀ ≫ b₀ ≅ a₀ ≫ s₁) (nT₀ : t₀ ≫ b₀ ≅ a₀ ≫ t₁)
    (nS₁ : s₁ ≫ b₁ ≅ a₁ ≫ s₂) (nT₁ : t₁ ≫ b₁ ≅ a₁ ≫ t₂)
    (h₀ : (e₀.hom ▷ b₀) ≫ nT₀.hom = nS₀.hom ≫ (a₀ ◁ e₁.hom))
    (h₁ : (e₁.hom ▷ b₁) ≫ nT₁.hom = nS₁.hom ≫ (a₁ ◁ e₂.hom)) :
    (e₀.hom ▷ b) ≫
        (whiskerLeftIso t₀ kB ≪≫ twoFactorNaturalityIso nT₀ nT₁ ≪≫
          whiskerRightIso kA.symm t₂).hom =
      (whiskerLeftIso s₀ kB ≪≫ twoFactorNaturalityIso nS₀ nS₁ ≪≫
        whiskerRightIso kA.symm s₂).hom ≫ (a ◁ e₂.hom) := by
  have h := twoFactorNaturalityIso_vertical_congr e₀ e₁ e₂ nS₀ nT₀ nS₁ nT₁ h₀ h₁
  simp only [whiskerRightIso_hom, whiskerLeftIso_hom] at h
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  rw [← whisker_exchange_assoc e₀.hom kB.hom]
  rw [← Category.assoc (e₀.hom ▷ (b₀ ≫ b₁))
    (twoFactorNaturalityIso nT₀ nT₁).hom (kA.inv ▷ t₂), h]
  simp only [Category.assoc]
  rw [whisker_exchange kA.inv e₂.hom]

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

open Category Bicategory

universe wB vB uB wC vC uC

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]

/-- The original compositor relates the image of a two-factor comparison to both mapped factors. -/
theorem map_twoFactorComparisonHom (H : B ⥤ᵖ C)
    {a b c : B} {m m' : a ⟶ b} {n n' : b ⟶ c}
    (sigma : m ⟶ m') (tau : n ⟶ n') :
    H.map₂ (twoFactorComparisonHom sigma tau) ≫ (H.mapComp m' n').hom =
      (H.mapComp m n).hom ≫ twoFactorComparisonHom (H.map₂ sigma) (H.map₂ tau) := by
  rw [twoFactorComparisonHom, H.map₂_comp, H.map₂_whisker_right, H.map₂_whisker_left]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id, twoFactorComparisonHom]

end CategoryTheory.Pseudofunctor
