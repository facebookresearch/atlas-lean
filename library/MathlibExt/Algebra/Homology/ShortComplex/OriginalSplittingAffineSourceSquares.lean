/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingMixedRectangles

/-!
# Modified splittings and morphism squares

Changing the source and target splitting coordinates by `x` and `y`
changes the defect by `x ≫ f.τ₁ - f.τ₃ ≫ y`. This gives the criterion
for modified sections to commute with a morphism, and the criterion
is preserved by composition.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {S T U : ShortComplex C}

/-- Modifications by `x` and `y` change the defect by `x ≫ f.τ₁ - f.τ₃ ≫ y`. -/
theorem sourceDefect_modify
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T)
    (x : S.X₃ ⟶ S.X₁) (y : T.X₃ ⟶ T.X₁) :
    sourceDefect (modify s x) (modify t y) f =
      sourceDefect s t f + x ≫ f.τ₁ - f.τ₃ ≫ y := by
  rw [sourceDefect_change_splittings,
    difference_modify, difference_modify]

/-- Modified sections commute exactly when `sourceDefect s t f + x ≫ f.τ₁ - f.τ₃ ≫ y = 0`. -/
theorem modify_section_square_iff
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T)
    (x : S.X₃ ⟶ S.X₁) (y : T.X₃ ⟶ T.X₁) :
    (modify s x).s ≫ f.τ₂ = f.τ₃ ≫ (modify t y).s ↔
      sourceDefect s t f + x ≫ f.τ₁ - f.τ₃ ≫ y = 0 := by
  rw [← sourceDefect_eq_zero_iff, sourceDefect_modify]

/-- If the base sections commute, the modified sections commute exactly when `x ≫ f.τ₁ = f.τ₃ ≫
y`. -/
theorem modify_section_square_iff_of_section_square
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T)
    (h : s.s ≫ f.τ₂ = f.τ₃ ≫ t.s)
    (x : S.X₃ ⟶ S.X₁) (y : T.X₃ ⟶ T.X₁) :
    (modify s x).s ≫ f.τ₂ = f.τ₃ ≫ (modify t y).s ↔
      x ≫ f.τ₁ = f.τ₃ ≫ y := by
  rw [modify_section_square_iff,
    (sourceDefect_eq_zero_iff s t f).mpr h, zero_add, sub_eq_zero]

/-- Commuting squares for modified sections are preserved by composition. -/
theorem modify_section_square_comp
    (s : S.Splitting) (t : T.Splitting) (u : U.Splitting)
    (f : S ⟶ T) (g : T ⟶ U)
    (x : S.X₃ ⟶ S.X₁) (y : T.X₃ ⟶ T.X₁) (z : U.X₃ ⟶ U.X₁)
    (hf : (modify s x).s ≫ f.τ₂ = f.τ₃ ≫ (modify t y).s)
    (hg : (modify t y).s ≫ g.τ₂ = g.τ₃ ≫ (modify u z).s) :
    (modify s x).s ≫ (f ≫ g).τ₂ =
      (f ≫ g).τ₃ ≫ (modify u z).s := by
  apply (sourceDefect_eq_zero_iff _ _ _).mp
  exact sourceDefect_comp_zero _ _ _ f g
    ((sourceDefect_eq_zero_iff _ _ _).mpr hf)
    ((sourceDefect_eq_zero_iff _ _ _).mpr hg)

end CategoryTheory.ShortComplex.Splitting
