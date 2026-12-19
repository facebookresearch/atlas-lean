/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingDifference

/-!
# Earned affine coordinates for actual native splitting choices

A supplied native splitting and an actual endpoint Hom map give a
new splitting by adding its first-map composite to the section and
subtracting its last-map composite from the retraction. The native
splitting equations prove this construction. Original difference
coordinates give its inverse, producing an actual equivalence of
choices without a supplied comparison outcome. Additive coefficients
retain the concrete modification data.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {S : ShortComplex C}

/-- A supplied original splitting and endpoint map construct an actual changed native splitting. -/
def originalModify (s : S.Splitting) (a : S.X₃ ⟶ S.X₁) : S.Splitting where
  r := s.r - S.g ≫ a
  s := s.s + a ≫ S.f
  f_r := by
    rw [Preadditive.comp_sub, s.f_r, ← Category.assoc, S.zero,
      Limits.zero_comp, sub_zero]
  s_g := by
    rw [Preadditive.add_comp, s.s_g, Category.assoc, S.zero,
      Limits.comp_zero, add_zero]
  id := by
    rw [Preadditive.sub_comp, Preadditive.comp_add]
    calc
      s.r ≫ S.f - (S.g ≫ a) ≫ S.f + (S.g ≫ s.s + S.g ≫ (a ≫ S.f)) =
          s.r ≫ S.f + S.g ≫ s.s := by
        rw [Category.assoc]
        abel
      _ = 𝟙 _ := s.id

/-- The actual original modified section retains its chosen endpoint coordinate. -/
theorem originalModify_section (s : S.Splitting) (a : S.X₃ ⟶ S.X₁) :
    (originalModify s a).s = s.s + a ≫ S.f := rfl

/-- The actual original modified retraction retains its chosen endpoint coordinate. -/
theorem originalModify_retraction (s : S.Splitting) (a : S.X₃ ⟶ S.X₁) :
    (originalModify s a).r = s.r - S.g ≫ a := rfl

/-- The original difference reader recovers the endpoint map from its actual modified splitting. -/
theorem originalDifference_modify (s : S.Splitting) (a : S.X₃ ⟶ S.X₁) :
    originalDifference s (originalModify s a) = a := by
  rw [originalDifference, originalModify_section, add_sub_cancel_left,
    Category.assoc, s.f_r, Category.comp_id]

/-- Actual original modification reconstructs every supplied target splitting from
its difference. -/
theorem originalModify_difference (s t : S.Splitting) :
    originalModify s (originalDifference s t) = t := by
  apply ext_s
  exact (section_eq_originalDifference s t).symm

/-- Actual original splitting choices are equivalent to their endpoint affine coordinates. -/
def originalSplittingCoordinates (s : S.Splitting) : S.Splitting ≃ (S.X₃ ⟶ S.X₁) where
  toFun t := originalDifference s t
  invFun a := originalModify s a
  left_inv := originalModify_difference s
  right_inv := originalDifference_modify s

/-- Original successive modifications add their actual endpoint coordinates in order. -/
theorem originalModify_add (s : S.Splitting) (a b : S.X₃ ⟶ S.X₁) :
    originalModify (originalModify s a) b = originalModify s (a + b) := by
  apply ext_s
  simp only [originalModify_section, Preadditive.add_comp, add_assoc]

variable {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  (H : C ⥤ D) [H.Additive]

/-- Actual additive coefficients retain the original changed native splitting. -/
theorem map_originalModify (s : S.Splitting) (a : S.X₃ ⟶ S.X₁) :
    (originalModify s a).map H = originalModify (s.map H) (H.map a) := by
  apply ext_s
  change H.map (s.s + a ≫ S.f) = H.map s.s + H.map a ≫ H.map S.f
  rw [H.map_add, H.map_comp]

end CategoryTheory.ShortComplex.Splitting
