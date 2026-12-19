/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingMixedRectangles

/-!
# Actual affine source squares for original splitting choices

The original supplied source-section square commutes exactly when
its original native-kernel defect is zero. Changing the source and
target splittings by actual endpoint maps changes that defect by the
ordered original endpoint square. This gives a precise compatibility
criterion and composite criterion for the changed choices. No desired
naturality, coordinate equality, or comparison isomorphism is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {S T U : ShortComplex C}

/-- Actual endpoint modifications retain the original affine source-defect law. -/
theorem originalSourceDefect_modify
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T)
    (x : S.X₃ ⟶ S.X₁) (y : T.X₃ ⟶ T.X₁) :
    originalSourceDefect (originalModify s x) (originalModify t y) f =
      originalSourceDefect s t f + x ≫ f.τ₁ - f.τ₃ ≫ y := by
  rw [originalSourceDefect_change_splittings,
    originalDifference_modify, originalDifference_modify]

/-- Actual changed supplied sections commute precisely when their original affine
defect vanishes. -/
theorem originalModify_source_square_iff
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T)
    (x : S.X₃ ⟶ S.X₁) (y : T.X₃ ⟶ T.X₁) :
    (originalModify s x).s ≫ f.τ₂ = f.τ₃ ≫ (originalModify t y).s ↔
      originalSourceDefect s t f + x ≫ f.τ₁ - f.τ₃ ≫ y = 0 := by
  rw [← originalSourceDefect_eq_zero_iff, originalSourceDefect_modify]

/-- For an actual original commuting section square, affine changes require exactly
the endpoint square. -/
theorem originalModify_source_square_iff_of_original_square
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T)
    (h : s.s ≫ f.τ₂ = f.τ₃ ≫ t.s)
    (x : S.X₃ ⟶ S.X₁) (y : T.X₃ ⟶ T.X₁) :
    (originalModify s x).s ≫ f.τ₂ = f.τ₃ ≫ (originalModify t y).s ↔
      x ≫ f.τ₁ = f.τ₃ ≫ y := by
  rw [originalModify_source_square_iff,
    (originalSourceDefect_eq_zero_iff s t f).mpr h, zero_add, sub_eq_zero]

/-- Two actual compatible original affine source changes yield a compatible composite change. -/
theorem originalModify_source_square_comp
    (s : S.Splitting) (t : T.Splitting) (u : U.Splitting)
    (f : S ⟶ T) (g : T ⟶ U)
    (x : S.X₃ ⟶ S.X₁) (y : T.X₃ ⟶ T.X₁) (z : U.X₃ ⟶ U.X₁)
    (hf : (originalModify s x).s ≫ f.τ₂ = f.τ₃ ≫ (originalModify t y).s)
    (hg : (originalModify t y).s ≫ g.τ₂ = g.τ₃ ≫ (originalModify u z).s) :
    (originalModify s x).s ≫ (f ≫ g).τ₂ =
      (f ≫ g).τ₃ ≫ (originalModify u z).s := by
  apply (originalSourceDefect_eq_zero_iff _ _ _).mp
  exact originalSourceDefect_comp_zero _ _ _ f g
    ((originalSourceDefect_eq_zero_iff _ _ _).mpr hf)
    ((originalSourceDefect_eq_zero_iff _ _ _).mpr hg)

end CategoryTheory.ShortComplex.Splitting
