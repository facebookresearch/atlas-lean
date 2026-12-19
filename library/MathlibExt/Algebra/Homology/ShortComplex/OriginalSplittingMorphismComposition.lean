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
# Composition of endpoint-defect morphisms

Morphisms with coordinates `(p,q,d)` and `(p′,q′,d′)` compose with
coordinates `(p ≫ p′,q ≫ q′,d ≫ p′ + q ≫ d′)`. The construction
preserves identity morphisms, additive functor images, and changes
of source and target splittings.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {S T U : ShortComplex C}

/-- Coordinate morphisms compose with endpoints `p ≫ p′`, `q ≫ q′` and defect `d ≫ p′ + q ≫ d′`. -/
theorem homMk_comp
    (s : S.Splitting) (t : T.Splitting) (u : U.Splitting)
    (p : S.X₁ ⟶ T.X₁) (q : S.X₃ ⟶ T.X₃) (d : S.X₃ ⟶ T.X₁)
    (p' : T.X₁ ⟶ U.X₁) (q' : T.X₃ ⟶ U.X₃) (d' : T.X₃ ⟶ U.X₁) :
    homMk s t p q d ≫ homMk t u p' q' d' =
      homMk s u (p ≫ p') (q ≫ q') (d ≫ p' + q ≫ d') := by
  apply hom_ext s u
  · rfl
  · rfl
  · rw [sourceDefect_comp, sourceDefect_homMk,
      sourceDefect_homMk, sourceDefect_homMk]
    rfl

/-- Identity endpoint maps and zero defect give the identity morphism. -/
theorem homMk_id (s : S.Splitting) :
    homMk s s (𝟙 S.X₁) (𝟙 S.X₃) 0 = 𝟙 S := by
  apply hom_ext s s
  · rfl
  · rfl
  · rw [sourceDefect_homMk, sourceDefect_id]

/-- A coordinate morphism with zero defect commutes with the chosen sections. -/
theorem homMk_section_square
    (s : S.Splitting) (t : T.Splitting)
    (p : S.X₁ ⟶ T.X₁) (q : S.X₃ ⟶ T.X₃) :
    s.s ≫ (homMk s t p q 0).τ₂ =
      (homMk s t p q 0).τ₃ ≫ t.s := by
  apply (sourceDefect_eq_zero_iff _ _ _).mp
  exact sourceDefect_homMk s t p q 0

variable {D : Type uD} [Category.{vD} D] [Preadditive D]
  (H : C ⥤ D) [H.Additive]

/-- An additive functor preserves the morphism constructed from endpoint and defect coordinates. -/
theorem map_homMk
    (s : S.Splitting) (t : T.Splitting)
    (p : S.X₁ ⟶ T.X₁) (q : S.X₃ ⟶ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    H.mapShortComplex.map (homMk s t p q d) =
      homMk (s.map H) (t.map H) (H.map p) (H.map q) (H.map d) := by
  apply hom_ext (s.map H) (t.map H)
  · rfl
  · rfl
  · rw [← map_sourceDefect, sourceDefect_homMk, sourceDefect_homMk]

/-- Changing splittings preserves the coordinate morphism after translating its defect
coordinate. -/
theorem homMk_change_splittings
    (s : S.Splitting) (t : T.Splitting) (s' : S.Splitting) (t' : T.Splitting)
    (p : S.X₁ ⟶ T.X₁) (q : S.X₃ ⟶ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    homMk s t p q d =
      homMk s' t' p q
        (d + difference s s' ≫ p - q ≫ difference t t') := by
  apply hom_ext s' t'
  · rfl
  · rfl
  · rw [sourceDefect_change_splittings, sourceDefect_homMk,
      sourceDefect_homMk]
    rfl

end CategoryTheory.ShortComplex.Splitting
