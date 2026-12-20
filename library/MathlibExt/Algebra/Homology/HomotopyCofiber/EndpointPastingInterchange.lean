/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.EndpointPastingHorizontal

/-!
# Interchange of horizontal composition and endpoint pasting

Pasting the composite endpoint homotopies and composing the two pasted square
maps give homotopic cofiber maps. The constructed comparison homotopy has zero
diagonal entries and one explicit secondary cross term. This retains the
specified homotopies and does not assert equality of the two cofiber maps.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits Preadditive HomologicalComplex

universe u v

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {F G F' G' F'' G'' : ChainComplex C ℤ}
  (φ : F ⟶ G) (φ' : F' ⟶ G') (φ'' : F'' ⟶ G'')
  [HasHomotopyCofiber φ] [HasHomotopyCofiber φ'] [HasHomotopyCofiber φ'']
  {u₀ u₁ : F ⟶ F'} {v₀ v₁ : G ⟶ G'}
  {u'₀ u'₁ : F' ⟶ F''} {v'₀ v'₁ : G' ⟶ G''}
  (h : Homotopy (φ ≫ v₀) (u₀ ≫ φ'))
  (h' : Homotopy (φ' ≫ v'₀) (u'₀ ≫ φ''))
  (a : Homotopy u₀ u₁) (b : Homotopy v₀ v₁)
  (a' : Homotopy u'₀ u'₁) (b' : Homotopy v'₀ v'₁)

/-- The actual comparison from pasting the composite square to composing the
pasted square maps. It uses the two previously constructed native homotopies. -/
def endpointPastingInterchangeHomotopy :
    Homotopy
      (endpointPastedCofiberMap φ φ''
        (compositionSquareHomotopy φ φ' φ'' u₀ v₀ h u'₀ v'₀ h')
        (a.comp a') (b.comp b') integerPredecessorWitness)
      (endpointPastedCofiberMap φ φ' h a b integerPredecessorWitness ≫
        endpointPastedCofiberMap φ' φ'' h' a' b' integerPredecessorWitness) :=
  (endpointPastingCofiberHomotopy φ φ''
      (compositionSquareHomotopy φ φ' φ'' u₀ v₀ h u'₀ v'₀ h')
      (a.comp a') (b.comp b')).symm.trans
    ((Homotopy.ofEq
      (homotopySquareMap_comp (φ := φ) (φ' := φ') (φ'' := φ'')
        (hc := integerPredecessorWitness) (u := u₀) (v := v₀) (h := h)
        (u' := u'₀) (v' := v'₀) (h' := h')).symm).trans
      (endpointPastingHorizontalHomotopy φ φ' φ'' h h' a b a' b'))

/-- Its components subtract the diagonal composite-pasting homotopy from the
horizontal homotopy, retaining the secondary correction. -/
lemma endpointPastingInterchangeHomotopy_hom (i j : ℤ) :
    (endpointPastingInterchangeHomotopy φ φ' φ'' h h' a b a' b').hom i j =
      -(endpointPastingCofiberHomotopy φ φ''
        (compositionSquareHomotopy φ φ' φ'' u₀ v₀ h u'₀ v'₀ h')
        (a.comp a') (b.comp b')).hom i j +
        (endpointPastingHorizontalHomotopy φ φ' φ'' h h' a b a' b').hom i j := by
  simp only [endpointPastingInterchangeHomotopy, Homotopy.trans_hom,
    Homotopy.symm_hom, Homotopy.ofEq_hom, zero_add]

/-- The shifted diagonal of the interchange homotopy cancels exactly. -/
lemma endpointPastingInterchangeHomotopy_inl_fst (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel j i) :
    inlX φ (i - 1) i (integerDownRel i) ≫
        (endpointPastingInterchangeHomotopy φ φ' φ'' h h' a b a' b').hom i j ≫
          fstX φ'' j (j - 1) (integerDownRel j) = 0 := by
  rw [endpointPastingInterchangeHomotopy_hom]
  simp only [comp_add, add_comp, comp_neg, neg_comp,
    endpointPastingCofiberHomotopy_inl_fst φ φ'' _ _ _ i j hij,
    endpointPastingHorizontalHomotopy_inl_fst φ φ' φ'' h h' a b a' b' i j hij,
    neg_neg, add_neg_cancel]

/-- The unshifted diagonal of the interchange homotopy also cancels. -/
lemma endpointPastingInterchangeHomotopy_inr_snd (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel j i) :
    inrX φ i ≫
        (endpointPastingInterchangeHomotopy φ φ' φ'' h h' a b a' b').hom i j ≫
          sndX φ'' j = 0 := by
  rw [endpointPastingInterchangeHomotopy_hom]
  simp only [comp_add, add_comp, comp_neg, neg_comp,
    endpointPastingCofiberHomotopy_inr_snd φ φ'' _ _ _ i j hij,
    endpointPastingHorizontalHomotopy_inr_snd φ φ' φ'' h h' a b a' b' i j hij,
    neg_add_cancel]

/-- The unshifted-to-shifted interchange entry is zero. -/
lemma endpointPastingInterchangeHomotopy_inr_fst (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel j i) :
    inrX φ i ≫
        (endpointPastingInterchangeHomotopy φ φ' φ'' h h' a b a' b').hom i j ≫
          fstX φ'' j (j - 1) (integerDownRel j) = 0 := by
  rw [endpointPastingInterchangeHomotopy_hom]
  simp only [comp_add, add_comp, comp_neg, neg_comp,
    endpointPastingCofiberHomotopy_inr_fst φ φ'' _ _ _ i j hij,
    endpointPastingHorizontalHomotopy_inr_fst φ φ' φ'' h h' a b a' b' i j hij,
    neg_zero, add_zero]

/-- The secondary interchange entry is the explicit correction,
with both square homotopies and both endpoint factors retained. -/
lemma endpointPastingInterchangeHomotopy_inl_snd (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel j i) :
    inlX φ (i - 1) i (integerDownRel i) ≫
        (endpointPastingInterchangeHomotopy φ φ' φ'' h h' a b a' b').hom i j ≫
          sndX φ'' j =
      (endpointPastedHomotopy φ φ' h a b).hom (i - 1) i ≫ b'.hom i j -
        a.hom (i - 1) (j - 1) ≫ h'.hom (j - 1) j := by
  rw [endpointPastingInterchangeHomotopy_hom]
  simp only [comp_add, add_comp, comp_neg, neg_comp,
    endpointPastingCofiberHomotopy_inl_snd φ φ'' _ _ _ i j hij,
    endpointPastingHorizontalHomotopy_inl_snd φ φ' φ'' h h' a b a' b' i j hij,
    neg_zero, zero_add]

/-- The comparison vanishes outside the native homotopy degree support. -/
lemma endpointPastingInterchangeHomotopy_hom_eq_zero (i j : ℤ)
    (hij : ¬ (ComplexShape.down ℤ).Rel j i) :
    (endpointPastingInterchangeHomotopy φ φ' φ'' h h' a b a' b').hom i j = 0 :=
  (endpointPastingInterchangeHomotopy φ φ' φ'' h h' a b a' b').zero i j hij

end HomologicalComplex.homotopyCofiber
