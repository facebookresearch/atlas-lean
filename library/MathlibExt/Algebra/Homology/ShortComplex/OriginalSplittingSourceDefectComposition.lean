/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingSourceDefect

/-!
# Original source-defect composition and additive coefficient transport

The section-square defect of a composite is the sum of the original
first defect postcomposed with the last first-endpoint map and the
original second defect precomposed with the first last-endpoint map.
Native target-kernel cancellation proves this ordered formula. Actual
additive coefficients map both supplied splittings and the original
source morphism, retaining the direct defect and its composition.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {S T U : ShortComplex C}

/-- Original supplied section defects retain ordered endpoint composition. -/
theorem originalSourceDefect_comp
    (s : S.Splitting) (t : T.Splitting) (u : U.Splitting)
    (f : S ⟶ T) (g : T ⟶ U) :
    originalSourceDefect s u (f ≫ g) =
      originalSourceDefect s t f ≫ g.τ₁ + f.τ₃ ≫ originalSourceDefect t u g := by
  letI := u.mono_f
  apply (cancel_mono U.f).mp
  rw [Preadditive.add_comp, originalSourceDefect_comp_f,
    Category.assoc, g.comm₁₂, ← Category.assoc,
    originalSourceDefect_comp_f, Category.assoc, originalSourceDefect_comp_f]
  simp only [ShortComplex.comp_τ₂, ShortComplex.comp_τ₃, Preadditive.sub_comp,
    Preadditive.comp_sub, Category.assoc]
  abel

/-- The original supplied splitting gives zero defect for the native identity source map. -/
theorem originalSourceDefect_id (s : S.Splitting) :
    originalSourceDefect s s (𝟙 S) = 0 := by
  apply (originalSourceDefect_eq_zero_iff s s (𝟙 S)).mpr
  simp only [ShortComplex.id_τ₂, ShortComplex.id_τ₃, Category.comp_id, Category.id_comp]

/-- Two original commuting section squares give a commuting composite section square. -/
theorem originalSourceDefect_comp_zero
    (s : S.Splitting) (t : T.Splitting) (u : U.Splitting)
    (f : S ⟶ T) (g : T ⟶ U)
    (hf : originalSourceDefect s t f = 0) (hg : originalSourceDefect t u g = 0) :
    originalSourceDefect s u (f ≫ g) = 0 := by
  rw [originalSourceDefect_comp, hf, hg, Limits.zero_comp, Limits.comp_zero, add_zero]

variable {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  (H : C ⥤ D) [H.Additive]

/-- Actual additive coefficients retain original source-map defect coordinates. -/
theorem map_originalSourceDefect
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T) :
    H.map (originalSourceDefect s t f) =
      originalSourceDefect (s.map H) (t.map H) (H.mapShortComplex.map f) := by
  change H.map ((s.s ≫ f.τ₂ - f.τ₃ ≫ t.s) ≫ t.r) =
    (H.map s.s ≫ H.map f.τ₂ - H.map f.τ₃ ≫ H.map t.s) ≫ H.map t.r
  rw [H.map_comp, H.map_sub, H.map_comp, H.map_comp]

/-- Actual additive coefficients retain ordered original source-defect composition. -/
theorem map_originalSourceDefect_comp
    (s : S.Splitting) (t : T.Splitting) (u : U.Splitting)
    (f : S ⟶ T) (g : T ⟶ U) :
    H.map (originalSourceDefect s u (f ≫ g)) =
      H.map (originalSourceDefect s t f) ≫ H.map g.τ₁ +
        H.map f.τ₃ ≫ H.map (originalSourceDefect t u g) := by
  rw [originalSourceDefect_comp, H.map_add, H.map_comp, H.map_comp]

end CategoryTheory.ShortComplex.Splitting
