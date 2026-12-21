/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Whole triangle and unit transfer through the same chosen edge isomorphisms

Every source triangle and complete edge comparison is retained. The
actual conjugated triangle uses exactly the inverse/forward factors
of the original chosen-map composition. Its comparison square and two
unit pastings follow from bicategorical exchange and naturality.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w

open CategoryTheory
open scoped Bicategory

namespace CategoryTheory.Bicategory.TriangleEdgeComparisonTransfer

variable {B : Type u} [Bicategory.{w, v} B] {x y z : B}

/-- The full target triangle keeps the same actual edge comparison factors and source triangle. -/
def triangle {f₀₁ g₀₁ : x ⟶ y} {f₁₂ g₁₂ : y ⟶ z} {f₀₂ g₀₂ : x ⟶ z}
    (c₀₁ : f₀₁ ≅ g₀₁) (c₁₂ : f₁₂ ≅ g₁₂) (c₀₂ : f₀₂ ≅ g₀₂)
    (t : f₀₁ ≫ f₁₂ ≅ f₀₂) : g₀₁ ≫ g₁₂ ≅ g₀₂ :=
  whiskerRightIso c₀₁.symm g₁₂ ≪≫ whiskerLeftIso f₀₁ c₁₂.symm ≪≫ t ≪≫ c₀₂

/-- All three complete edge comparisons commute with the same actual conjugated triangle. -/
theorem comparison {f₀₁ g₀₁ : x ⟶ y} {f₁₂ g₁₂ : y ⟶ z} {f₀₂ g₀₂ : x ⟶ z}
    (c₀₁ : f₀₁ ≅ g₀₁) (c₁₂ : f₁₂ ≅ g₁₂) (c₀₂ : f₀₂ ≅ g₀₂)
    (t : f₀₁ ≫ f₁₂ ≅ f₀₂) :
    c₀₁.hom ▷ f₁₂ ≫ g₀₁ ◁ c₁₂.hom ≫ (triangle c₀₁ c₁₂ c₀₂ t).hom = t.hom ≫ c₀₂.hom := by
  simp only [triangle, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [← whisker_exchange_assoc c₀₁.hom c₁₂.hom]
  simp only [hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv_assoc]

/-- The full target diagonal unit retains the same original source unit and inverse edge comparison. -/
def unit {e g : x ⟶ x} (c : e ≅ g) (i : e ≅ 𝟙 x) : g ≅ 𝟙 x := c.symm ≪≫ i

/-- The same complete edge comparisons preserve the actual left unit pasting. -/
theorem left_unit {e g : x ⟶ x} {f h : x ⟶ y}
    (ce : e ≅ g) (cf : f ≅ h) (i : e ≅ 𝟙 x) (t : e ≫ f ≅ f)
    (ht : i.inv ▷ f ≫ t.hom = (λ_ f).hom) :
    (unit ce i).inv ▷ h ≫ (triangle ce cf cf t).hom = (λ_ h).hom := by
  simp only [unit, triangle, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight, Category.assoc]
  simp only [hom_inv_whiskerRight_assoc]
  rw [← whisker_exchange_assoc i.inv cf.inv]
  have h := congrArg (fun t => t ≫ cf.hom) ht
  simp only [Category.assoc] at h
  rw [h]
  simp only [id_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Both entire original inverse comparisons preserve the full right unit pasting. -/
theorem right_unit {e g : y ⟶ y} {f h : x ⟶ y}
    (ce : e ≅ g) (cf : f ≅ h) (i : e ≅ 𝟙 y) (t : f ≫ e ≅ f)
    (ht : f ◁ i.inv ≫ t.hom = (ρ_ f).hom) :
    h ◁ (unit ce i).inv ≫ (triangle cf ce cf t).hom = (ρ_ h).hom := by
  simp only [unit, triangle, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc]
  rw [whisker_exchange_assoc cf.inv ce.hom]
  simp only [whiskerLeft_hom_inv_assoc]
  rw [whisker_exchange_assoc cf.inv i.inv]
  have h := congrArg (fun t => t ≫ cf.hom) ht
  simp only [Category.assoc] at h
  rw [h]
  simp only [whiskerRight_id, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

end CategoryTheory.Bicategory.TriangleEdgeComparisonTransfer
