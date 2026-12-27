/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingSourceDefect

/-!
# Composition and additive images of section defects

The defect of `f ≫ g` is `sourceDefect s t f ≫ g.τ₁ +
f.τ₃ ≫ sourceDefect t u g`. Identity morphisms have zero defect.
Additive functors preserve both defects and this composition formula.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {S T U : ShortComplex C}

/-- The defect of a composite is `sourceDefect s t f ≫ g.τ₁ + f.τ₃ ≫ sourceDefect t u g`. -/
theorem sourceDefect_comp
    (s : S.Splitting) (t : T.Splitting) (u : U.Splitting)
    (f : S ⟶ T) (g : T ⟶ U) :
    sourceDefect s u (f ≫ g) =
      sourceDefect s t f ≫ g.τ₁ + f.τ₃ ≫ sourceDefect t u g := by
  let := u.mono_f
  apply (cancel_mono U.f).mp
  rw [Preadditive.add_comp, sourceDefect_comp_f,
    Category.assoc, g.comm₁₂, ← Category.assoc,
    sourceDefect_comp_f, Category.assoc, sourceDefect_comp_f]
  simp only [ShortComplex.comp_τ₂, ShortComplex.comp_τ₃, Preadditive.sub_comp,
    Preadditive.comp_sub, Category.assoc]
  abel

/-- The identity short-complex morphism has zero defect relative to one splitting. -/
theorem sourceDefect_id (s : S.Splitting) :
    sourceDefect s s (𝟙 S) = 0 := by
  apply (sourceDefect_eq_zero_iff s s (𝟙 S)).mpr
  simp only [ShortComplex.id_τ₂, ShortComplex.id_τ₃, Category.comp_id, Category.id_comp]

/-- A composite of two morphisms commuting with the chosen sections also commutes with them. -/
theorem sourceDefect_comp_zero
    (s : S.Splitting) (t : T.Splitting) (u : U.Splitting)
    (f : S ⟶ T) (g : T ⟶ U)
    (hf : sourceDefect s t f = 0) (hg : sourceDefect t u g = 0) :
    sourceDefect s u (f ≫ g) = 0 := by
  rw [sourceDefect_comp, hf, hg, Limits.zero_comp, Limits.comp_zero, add_zero]

variable {D : Type uD} [Category.{vD} D] [Preadditive D]
  (H : C ⥤ D) [H.Additive]

/-- An additive functor maps a section defect to the defect of the mapped short-complex
morphism. -/
theorem map_sourceDefect
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T) :
    H.map (sourceDefect s t f) =
      sourceDefect (s.map H) (t.map H) (H.mapShortComplex.map f) := by
  change H.map ((s.s ≫ f.τ₂ - f.τ₃ ≫ t.s) ≫ t.r) =
    (H.map s.s ≫ H.map f.τ₂ - H.map f.τ₃ ≫ H.map t.s) ≫ H.map t.r
  rw [H.map_comp, H.map_sub, H.map_comp, H.map_comp]

/-- An additive functor preserves the ordered defect formula for a composite. -/
theorem map_sourceDefect_comp
    (s : S.Splitting) (t : T.Splitting) (u : U.Splitting)
    (f : S ⟶ T) (g : T ⟶ U) :
    H.map (sourceDefect s u (f ≫ g)) =
      H.map (sourceDefect s t f) ≫ H.map g.τ₁ +
        H.map f.τ₃ ≫ H.map (sourceDefect t u g) := by
  rw [sourceDefect_comp, H.map_add, H.map_comp, H.map_comp]

end CategoryTheory.ShortComplex.Splitting
