/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Genuine tetrahedral coherence of whole identity-normalized triangle choices

Six full hom-category isomorphisms to the SAME identity construct all
four triangles. Their actual two pastings agree by bicategorical
naturality and the original unit/associator coherence. No tetrahedral
or monoidal coherence outcome is a supplied hypothesis.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w

open CategoryTheory
open scoped Bicategory

namespace CategoryTheory.Bicategory.NormalizedIdentityTriangles

variable {B : Type u} [Bicategory.{w, v} B] {x : B}

/-- The two SAME full original identity normalization maps construct the complete composite normalization. -/
def collapse {f g : x ⟶ x} (i : f ≅ 𝟙 x) (j : g ≅ 𝟙 x) : f ≫ g ≅ 𝟙 x :=
  whiskerRightIso i g ≪≫ leftUnitor g ≪≫ j

/-- The complete triangle retains all three actual whole identity normalization maps. -/
def triangle {f g h : x ⟶ x} (i : f ≅ 𝟙 x) (j : g ≅ 𝟙 x) (k : h ≅ 𝟙 x) : f ≫ g ≅ h :=
  collapse i j ≪≫ k.symm

/-- All four actual constructed triangles satisfy the genuine entire tetrahedral pasting equation. -/
theorem tetrahedron {f₀₁ f₁₂ f₂₃ f₀₂ f₁₃ f₀₃ : x ⟶ x}
    (i₀₁ : f₀₁ ≅ 𝟙 x) (i₁₂ : f₁₂ ≅ 𝟙 x) (i₂₃ : f₂₃ ≅ 𝟙 x)
    (i₀₂ : f₀₂ ≅ 𝟙 x) (i₁₃ : f₁₃ ≅ 𝟙 x) (i₀₃ : f₀₃ ≅ 𝟙 x) :
    (triangle i₀₁ i₁₂ i₀₂).hom ▷ f₂₃ ≫ (triangle i₀₂ i₂₃ i₀₃).hom =
    (α_ f₀₁ f₁₂ f₂₃).hom ≫ f₀₁ ◁ (triangle i₁₂ i₂₃ i₁₃).hom ≫ (triangle i₀₁ i₁₃ i₀₃).hom := by
  simp [triangle, collapse]
  rw [whisker_exchange_assoc i₀₁.hom i₁₃.inv]
  simp only [leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
  rw [whisker_exchange_assoc i₀₁.hom i₂₃.hom,
    whisker_exchange_assoc i₀₁.hom (λ_ f₂₃).hom,
    whisker_exchange_assoc i₀₁.hom (i₁₂.hom ▷ f₂₃)]
  simp only [leftUnitor_naturality_assoc]
  rw [associator_naturality_left_assoc]

/-- The SAME diagonal identity normalization supplies the complete left unit law of the constructed triangle. -/
theorem left_unit {f g : x ⟶ x} (i : f ≅ 𝟙 x) (j : g ≅ 𝟙 x) :
    i.inv ▷ g ≫ (triangle i j j).hom = (λ_ g).hom := by
  simp [triangle, collapse]

/-- The whole diagonal normalization and the actual bicategory unitors give the complete right unit law. -/
theorem right_unit {f g : x ⟶ x} (i : f ≅ 𝟙 x) (j : g ≅ 𝟙 x) :
    f ◁ j.inv ≫ (triangle i j i).hom = (ρ_ f).hom := by
  simp only [triangle, collapse, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  rw [whisker_exchange_assoc i.hom j.inv]
  simp only [leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
  rw [unitors_equal, rightUnitor_naturality_assoc]
  simp

end CategoryTheory.Bicategory.NormalizedIdentityTriangles
