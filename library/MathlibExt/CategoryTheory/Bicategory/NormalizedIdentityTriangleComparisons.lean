/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.NormalizedIdentityTriangles
import MathlibExt.CategoryTheory.Bicategory.IdentityNormalizationComparison

/-!
# Genuine whole comparison naturality of identity-normalized triangles

The complete comparison between two normalizations is their actual
hom-category Iso through the SAME identity. Its horizontal pasting
commutes with the full constructed triangles by bicategorical
naturality. No triangle comparison outcome is assumed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w

open CategoryTheory
open scoped Bicategory

namespace CategoryTheory.Bicategory.NormalizedIdentityTriangles

variable {B : Type u} [Bicategory.{w, v} B] {x : B}

/-- The complete first-factor comparison retains the SAME composite normalization. -/
theorem collapse_first {f f' g : x ⟶ x} (c : f ≅ f') (i : f' ≅ 𝟙 x) (j : g ≅ 𝟙 x) :
    whiskerRightIso c g ≪≫ collapse i j = collapse (c ≪≫ i) j := by
  apply Iso.ext
  simp [collapse]

/-- Whole interchange and left-unitor naturality retain the actual second-factor normalization. -/
theorem collapse_second {f g g' : x ⟶ x} (i : f ≅ 𝟙 x) (c : g ≅ g') (j : g' ≅ 𝟙 x) :
    whiskerLeftIso f c ≪≫ collapse i j = collapse i (c ≪≫ j) := by
  apply Iso.ext
  simp only [collapse, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [whisker_exchange_assoc i.hom c.hom]
  simp only [leftUnitor_naturality_assoc]

/-- Both whole edge comparisons retain the actual full two-factor normalization. -/
theorem collapse_comparison {f₀₁ f₁₂ g₀₁ g₁₂ : x ⟶ x}
    (i₀₁ : f₀₁ ≅ 𝟙 x) (i₁₂ : f₁₂ ≅ 𝟙 x)
    (j₀₁ : g₀₁ ≅ 𝟙 x) (j₁₂ : g₁₂ ≅ 𝟙 x) :
    (whiskerRightIso (comparison i₀₁ j₀₁) f₁₂ ≪≫
      whiskerLeftIso g₀₁ (comparison i₁₂ j₁₂)) ≪≫ collapse j₀₁ j₁₂ = collapse i₀₁ i₁₂ := by
  rw [Iso.trans_assoc, collapse_second, collapse_first]
  simp [comparison, Iso.trans_assoc]

/-- All three complete actual comparisons commute with the SAME full constructed identity-normalized triangle. -/
theorem triangle_comparison {f₀₁ f₁₂ f₀₂ g₀₁ g₁₂ g₀₂ : x ⟶ x}
    (i₀₁ : f₀₁ ≅ 𝟙 x) (i₁₂ : f₁₂ ≅ 𝟙 x) (i₀₂ : f₀₂ ≅ 𝟙 x)
    (j₀₁ : g₀₁ ≅ 𝟙 x) (j₁₂ : g₁₂ ≅ 𝟙 x) (j₀₂ : g₀₂ ≅ 𝟙 x) :
    (whiskerRightIso (comparison i₀₁ j₀₁) f₁₂ ≪≫
      whiskerLeftIso g₀₁ (comparison i₁₂ j₁₂)) ≪≫ triangle j₀₁ j₁₂ j₀₂ =
        triangle i₀₁ i₁₂ i₀₂ ≪≫ comparison i₀₂ j₀₂ := by
  apply Iso.ext
  have hc := congrArg (fun t => t.hom ≫ j₀₂.inv) (collapse_comparison i₀₁ i₁₂ j₀₁ j₁₂)
  simpa only [triangle, comparison, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc] using hc

end CategoryTheory.Bicategory.NormalizedIdentityTriangles
