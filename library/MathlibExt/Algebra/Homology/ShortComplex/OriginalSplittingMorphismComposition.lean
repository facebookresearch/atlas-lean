/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingMorphismCoordinates
public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingMixedRectangles

/-!
# Ordered composition of actual original split-row morphism coordinates

Original endpoint and section-defect coordinates reconstruct an
actual native short-complex map. Composition retains the two original
endpoint composites and the ordered defect sum. Identity, actual
coefficient mapping and changes of supplied splitting choices respect
those same original coordinates. The reconstruction equality is proved
from endpoint and defect uniqueness, with no expected morphism outcome.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {S T U : ShortComplex C}

/-- Original coordinate morphisms compose with their actual ordered endpoint-defect law. -/
theorem originalMorphism_comp
    (s : S.Splitting) (t : T.Splitting) (u : U.Splitting)
    (p : S.X₁ ⟶ T.X₁) (q : S.X₃ ⟶ T.X₃) (d : S.X₃ ⟶ T.X₁)
    (p' : T.X₁ ⟶ U.X₁) (q' : T.X₃ ⟶ U.X₃) (d' : T.X₃ ⟶ U.X₁) :
    originalMorphism s t p q d ≫ originalMorphism t u p' q' d' =
      originalMorphism s u (p ≫ p') (q ≫ q') (d ≫ p' + q ≫ d') := by
  apply originalMorphism_ext_endpoints_defect s u
  · rfl
  · rfl
  · rw [originalSourceDefect_comp, originalMorphism_defect,
      originalMorphism_defect, originalMorphism_defect]
    rfl

/-- The original identity source morphism has identity endpoints and zero section defect. -/
theorem originalMorphism_id (s : S.Splitting) :
    originalMorphism s s (𝟙 S.X₁) (𝟙 S.X₃) 0 = 𝟙 S := by
  apply originalMorphism_ext_endpoints_defect s s
  · rfl
  · rfl
  · rw [originalMorphism_defect, originalSourceDefect_id]

/-- Zero endpoint-defect coordinate retains the actual original compatible section square. -/
theorem originalMorphism_section_square
    (s : S.Splitting) (t : T.Splitting)
    (p : S.X₁ ⟶ T.X₁) (q : S.X₃ ⟶ T.X₃) :
    s.s ≫ (originalMorphism s t p q 0).τ₂ =
      (originalMorphism s t p q 0).τ₃ ≫ t.s := by
  apply (originalSourceDefect_eq_zero_iff _ _ _).mp
  exact originalMorphism_defect s t p q 0

variable {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  (H : C ⥤ D) [H.Additive]

/-- Actual additive coefficient mapping retains original endpoint-defect morphism construction. -/
theorem map_originalMorphism
    (s : S.Splitting) (t : T.Splitting)
    (p : S.X₁ ⟶ T.X₁) (q : S.X₃ ⟶ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    H.mapShortComplex.map (originalMorphism s t p q d) =
      originalMorphism (s.map H) (t.map H) (H.map p) (H.map q) (H.map d) := by
  apply originalMorphism_ext_endpoints_defect (s.map H) (t.map H)
  · rfl
  · rfl
  · rw [← map_originalSourceDefect, originalMorphism_defect, originalMorphism_defect]

/-- Actual original affine splitting changes retain the coordinate form of a fixed
source morphism. -/
theorem originalMorphism_change_splittings
    (s : S.Splitting) (t : T.Splitting) (s' : S.Splitting) (t' : T.Splitting)
    (p : S.X₁ ⟶ T.X₁) (q : S.X₃ ⟶ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    originalMorphism s t p q d =
      originalMorphism s' t' p q
        (d + originalDifference s s' ≫ p - q ≫ originalDifference t t') := by
  apply originalMorphism_ext_endpoints_defect s' t'
  · rfl
  · rfl
  · rw [originalSourceDefect_change_splittings, originalMorphism_defect,
      originalMorphism_defect]
    rfl

end CategoryTheory.ShortComplex.Splitting
