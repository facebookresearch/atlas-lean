/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingMixedRectangles

/-!
# Faithful additive coefficients reflect original splitting data

The actual mapped difference coordinate is the additive image of
the original coordinate. Faithfulness reflects its vanishing and
hence equality of supplied original splitting choices. The same
native map-injectivity reflects the original source-section defect
and its commuting square, without kernel preservation or a global
model-existence premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  (H : C ⥤ D) [H.Additive] [H.Faithful]
  {S T : ShortComplex C}

/-- Faithful additive coefficients reflect equality of the original
splitting-difference coordinates. -/
theorem originalDifference_map_eq_iff
    (s t u v : S.Splitting) :
    originalDifference (s.map H) (t.map H) =
        originalDifference (u.map H) (v.map H) ↔
      originalDifference s t = originalDifference u v := by
  rw [← map_originalDifference, ← map_originalDifference]
  exact ⟨H.map_injective, congrArg H.map⟩

/-- Faithful additive coefficients reflect original splitting-difference vanishing. -/
theorem originalDifference_map_zero_iff (s t : S.Splitting) :
    originalDifference (s.map H) (t.map H) = 0 ↔ originalDifference s t = 0 := by
  rw [← map_originalDifference, ← H.map_zero]
  exact ⟨H.map_injective, congrArg H.map⟩

/-- Faithful additive coefficients reflect equality of the supplied original native splittings. -/
theorem originalSplitting_map_eq_iff (s t : S.Splitting) : s.map H = t.map H ↔ s = t := by
  rw [← originalDifference_eq_zero_iff, originalDifference_map_zero_iff,
    originalDifference_eq_zero_iff]

/-- Faithful additive coefficients reflect vanishing of the actual original
source-section defect. -/
theorem originalSourceDefect_map_zero_iff
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T) :
    originalSourceDefect (s.map H) (t.map H) (H.mapShortComplex.map f) = 0 ↔
      originalSourceDefect s t f = 0 := by
  rw [← map_originalSourceDefect, ← H.map_zero]
  exact ⟨H.map_injective, congrArg H.map⟩

/-- Faithful additive coefficients reflect the actual original supplied section square. -/
theorem originalSectionSquare_map_iff
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T) :
    H.map s.s ≫ H.map f.τ₂ = H.map f.τ₃ ≫ H.map t.s ↔
      s.s ≫ f.τ₂ = f.τ₃ ≫ t.s := by
  rw [← H.map_comp, ← H.map_comp]
  exact ⟨H.map_injective, congrArg H.map⟩

/-- Faithful additive coefficients reflect original affine splitting-modification equality. -/
theorem originalModify_map_eq_iff
    (s : S.Splitting) (a b : S.X₃ ⟶ S.X₁) :
    (originalModify s a).map H = (originalModify s b).map H ↔ a = b := by
  rw [originalSplitting_map_eq_iff]
  constructor
  · intro h
    have hd := congrArg (originalDifference s) h
    simpa only [originalDifference_modify] using hd
  · rintro rfl
    rfl

end CategoryTheory.ShortComplex.Splitting
