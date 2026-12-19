/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingCoefficientChange

/-!
# Original mixed source and coefficient rectangles of splitting defects

An actual source morphism between original rows and an actual
coefficient transformation retain the original endpoint difference
square. Native naturality applies to the original source-defect
coordinate. Two original source maps and two coefficient stages
therefore retain the ordered defect sum across the mixed rectangle,
without forcing the supplied splittings to be natural.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  {H K L : C ⥤ D} [H.Additive] [K.Additive] [L.Additive]
  {S T U : ShortComplex C}

/-- Actual coefficient transformations retain the original source-defect endpoint square. -/
theorem originalSourceDefect_coefficient_square
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T) (a : H ⟶ K) :
    originalSourceDefect (s.map H) (t.map H) (H.mapShortComplex.map f) ≫ a.app T.X₁ =
      a.app S.X₃ ≫ originalSourceDefect (s.map K) (t.map K) (K.mapShortComplex.map f) := by
  rw [← map_originalSourceDefect, ← map_originalSourceDefect]
  exact a.naturality (originalSourceDefect s t f)

/-- Actual two-stage coefficients retain the original source-defect endpoint rectangle. -/
theorem originalSourceDefect_two_coefficients
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T) (a : H ⟶ K) (b : K ⟶ L) :
    originalSourceDefect (s.map H) (t.map H) (H.mapShortComplex.map f) ≫
        a.app T.X₁ ≫ b.app T.X₁ =
      a.app S.X₃ ≫ b.app S.X₃ ≫
        originalSourceDefect (s.map L) (t.map L) (L.mapShortComplex.map f) := by
  rw [← Category.assoc, originalSourceDefect_coefficient_square, Category.assoc,
    originalSourceDefect_coefficient_square, ← Category.assoc]

/-- Actual source composition and coefficient change retain the same ordered original defect sum. -/
theorem originalSourceDefect_source_coefficient_rectangle
    (s : S.Splitting) (t : T.Splitting) (u : U.Splitting)
    (f : S ⟶ T) (g : T ⟶ U) (a : H ⟶ K) :
    (H.map (originalSourceDefect s t f) ≫ H.map g.τ₁ +
      H.map f.τ₃ ≫ H.map (originalSourceDefect t u g)) ≫ a.app U.X₁ =
      a.app S.X₃ ≫ (K.map (originalSourceDefect s t f) ≫ K.map g.τ₁ +
        K.map f.τ₃ ≫ K.map (originalSourceDefect t u g)) := by
  rw [← map_originalSourceDefect_comp, ← map_originalSourceDefect_comp]
  exact a.naturality (originalSourceDefect s u (f ≫ g))

/-- Actual original affine splitting changes retain the coefficient endpoint square
for source defects. -/
theorem originalSourceDefect_changed_splittings_coefficient_square
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T)
    (x : S.X₃ ⟶ S.X₁) (y : T.X₃ ⟶ T.X₁) (a : H ⟶ K) :
    H.map (originalSourceDefect (originalModify s x) (originalModify t y) f) ≫
        a.app T.X₁ =
      a.app S.X₃ ≫
        K.map (originalSourceDefect (originalModify s x) (originalModify t y) f) :=
  a.naturality (originalSourceDefect (originalModify s x) (originalModify t y) f)

end CategoryTheory.ShortComplex.Splitting
