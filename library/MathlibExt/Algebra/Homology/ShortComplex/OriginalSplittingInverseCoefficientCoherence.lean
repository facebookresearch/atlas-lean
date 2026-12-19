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
# Actual inverse-coordinate coherence under additive coefficients

Original inverse defects are negative ordered composites of actual
endpoint inverse maps. An arbitrary additive coefficient retains
that concrete inverse coordinate and the native constructed forward
and inverse source maps. The underlying maps use only native mapIso
and mapShortComplex, while their actual endpoint-defect coordinates
remain visible; no global exactness or kernel preservation is needed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  (H : C ⥤ D) [H.Additive] {S T : ShortComplex C}

/-- Actual additive coefficients retain the ordered original endpoint inverse-defect formula. -/
theorem map_originalInverseDefect
    (p : S.X₁ ≅ T.X₁) (q : S.X₃ ≅ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    H.map (originalInverseDefect p q d) =
      originalInverseDefect (H.mapIso p) (H.mapIso q) (H.map d) := by
  change H.map (-(q.inv ≫ d ≫ p.inv)) = -(H.map q.inv ≫ H.map d ≫ H.map p.inv)
  rw [H.map_neg, H.map_comp, H.map_comp]

/-- Actual additive coefficients retain the original coordinate isomorphism's forward source map. -/
theorem map_originalMorphismIso_hom
    (s : S.Splitting) (t : T.Splitting)
    (p : S.X₁ ≅ T.X₁) (q : S.X₃ ≅ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    H.mapShortComplex.map (originalMorphismIso s t p q d).hom =
      (originalMorphismIso (s.map H) (t.map H) (H.mapIso p) (H.mapIso q) (H.map d)).hom :=
  map_originalMorphism H s t p.hom q.hom d

/-- Actual additive coefficients retain the original coordinate isomorphism's inverse source map. -/
theorem map_originalMorphismIso_inv
    (s : S.Splitting) (t : T.Splitting)
    (p : S.X₁ ≅ T.X₁) (q : S.X₃ ≅ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    H.mapShortComplex.map (originalMorphismIso s t p q d).inv =
      (originalMorphismIso (s.map H) (t.map H) (H.mapIso p) (H.mapIso q) (H.map d)).inv := by
  change H.mapShortComplex.map
      (originalMorphism t s p.inv q.inv (originalInverseDefect p q d)) = _
  rw [map_originalMorphism, map_originalInverseDefect]
  rfl

/-- Faithful additive coefficients reflect the actual original inverse-defect coordinate. -/
theorem map_originalInverseDefect_eq_zero_iff [H.Faithful]
    (p : S.X₁ ≅ T.X₁) (q : S.X₃ ≅ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    originalInverseDefect (H.mapIso p) (H.mapIso q) (H.map d) = 0 ↔
      originalInverseDefect p q d = 0 := by
  rw [← map_originalInverseDefect, ← H.map_zero]
  exact ⟨H.map_injective, congrArg H.map⟩

/-- The actual original inverse defect vanishes exactly when its forward defect
coordinate vanishes. -/
theorem originalInverseDefect_eq_zero_iff
    (p : S.X₁ ≅ T.X₁) (q : S.X₃ ≅ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    originalInverseDefect p q d = 0 ↔ d = 0 := by
  constructor
  · intro h
    have hw := originalInverseDefect_left p q d
    rw [h, Limits.comp_zero, add_zero] at hw
    have hz := congrArg (fun a : S.X₃ ⟶ S.X₁ => a ≫ p.hom) hw
    simpa only [Category.assoc, p.inv_hom_id, Category.comp_id, Limits.zero_comp] using hz
  · rintro rfl
    simp only [originalInverseDefect, Limits.comp_zero, Limits.zero_comp, neg_zero]

end CategoryTheory.ShortComplex.Splitting
