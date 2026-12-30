/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingMorphismIsomorphisms
public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingFaithfulReflection

/-!
# Additive images of inverse coordinates

An additive functor preserves inverse-defect coordinates and the
forward and inverse maps of the coordinate isomorphism. Faithful
functors that preserve zero morphisms reflect vanishing of inverse
defects; faithful additive functors are a special case.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (H : C ⥤ D) [H.Additive] {S T : ShortComplex C}

/-- An additive functor preserves the inverse-defect formula. -/
theorem map_inverseDefect
    (p : S.X₁ ≅ T.X₁) (q : S.X₃ ≅ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    H.map (inverseDefect p q d) =
      inverseDefect (S := S.map H) (T := T.map H)
        (H.mapIso p) (H.mapIso q) (H.map d) := by
  change H.map (-(q.inv ≫ d ≫ p.inv)) = -(H.map q.inv ≫ H.map d ≫ H.map p.inv)
  rw [H.map_neg, H.map_comp, H.map_comp]

/-- An additive functor preserves the forward map of the coordinate isomorphism. -/
theorem map_isoMk_hom
    (s : S.Splitting) (t : T.Splitting)
    (p : S.X₁ ≅ T.X₁) (q : S.X₃ ≅ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    H.mapShortComplex.map (isoMk s t p q d).hom =
      (isoMk (s.map H) (t.map H) (H.mapIso p) (H.mapIso q) (H.map d)).hom :=
  map_homMk H s t p.hom q.hom d

/-- An additive functor preserves the inverse map of the coordinate isomorphism. -/
theorem map_isoMk_inv
    (s : S.Splitting) (t : T.Splitting)
    (p : S.X₁ ≅ T.X₁) (q : S.X₃ ≅ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    H.mapShortComplex.map (isoMk s t p q d).inv =
      (isoMk (s.map H) (t.map H) (H.mapIso p) (H.mapIso q) (H.map d)).inv := by
  change H.mapShortComplex.map
      (homMk t s p.inv q.inv (inverseDefect (S := S) (T := T) p q d)) =
    homMk (t.map H) (s.map H) (H.map p.inv) (H.map q.inv)
      (inverseDefect (S := S.map H) (T := T.map H)
        (H.mapIso p) (H.mapIso q) (H.map d))
  rw [map_homMk, map_inverseDefect]

omit [H.Additive] in
/-- A faithful functor that preserves zero morphisms reflects vanishing of the inverse-defect
coordinate. Faithful additive functors are a special case. -/
theorem map_inverseDefect_eq_zero_iff [H.PreservesZeroMorphisms] [H.Faithful]
    (p : S.X₁ ≅ T.X₁) (q : S.X₃ ≅ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    inverseDefect (S := S.map H) (T := T.map H)
      (H.mapIso p) (H.mapIso q) (H.map d) = 0 ↔
      inverseDefect p q d = 0 := by
  change -(H.map q.inv ≫ H.map d ≫ H.map p.inv) = 0 ↔ -(q.inv ≫ d ≫ p.inv) = 0
  rw [neg_eq_zero, neg_eq_zero, ← H.map_comp, ← H.map_comp, ← H.map_zero]
  exact Functor.map_injective_iff H (q.inv ≫ d ≫ p.inv) 0

/-- The inverse defect vanishes exactly when the forward defect vanishes. -/
theorem inverseDefect_eq_zero_iff
    (p : S.X₁ ≅ T.X₁) (q : S.X₃ ≅ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    inverseDefect p q d = 0 ↔ d = 0 := by
  constructor
  · intro h
    have hw := inverseDefect_left p q d
    rw [h, Limits.comp_zero, add_zero] at hw
    have hz := congrArg (fun a : S.X₃ ⟶ S.X₁ => a ≫ p.hom) hw
    simpa only [Category.assoc, p.inv_hom_id, Category.comp_id, Limits.zero_comp] using hz
  · rintro rfl
    simp only [inverseDefect, Limits.comp_zero, Limits.zero_comp, neg_zero]

end CategoryTheory.ShortComplex.Splitting
