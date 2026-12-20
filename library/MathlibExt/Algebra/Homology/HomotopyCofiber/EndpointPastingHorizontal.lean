/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.EndpointPastingReaders
public import MathlibExt.Algebra.Homology.HomotopyCofiber.HomotopySquareComposition

/-!
# Horizontal composition of endpoint-pasting homotopies

Changing the endpoints of two composable specified squares induces the native
composite homotopy between the composite cofiber maps. Its shifted and unshifted
diagonals are the composed endpoint homotopies. Its shifted-to-unshifted entry
retains the two secondary correction terms involving the square homotopies.
That entry need not vanish, even if every endpoint map is zero.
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

/-- The native composite of the two constructed cofiber homotopies. -/
def endpointPastingHorizontalHomotopy :
    Homotopy
      (homotopySquareMap φ φ' integerPredecessorWitness u₀ v₀ h ≫
        homotopySquareMap φ' φ'' integerPredecessorWitness u'₀ v'₀ h')
      (endpointPastedCofiberMap φ φ' h a b integerPredecessorWitness ≫
        endpointPastedCofiberMap φ' φ'' h' a' b' integerPredecessorWitness) :=
  (endpointPastingCofiberHomotopy φ φ' h a b).comp
    (endpointPastingCofiberHomotopy φ' φ'' h' a' b')

/-- Horizontal composition retains the two transported homotopy components. -/
lemma endpointPastingHorizontalHomotopy_hom (i j : ℤ) :
    (endpointPastingHorizontalHomotopy φ φ' φ'' h h' a b a' b').hom i j =
      (endpointPastingCofiberHomotopy φ φ' h a b).hom i j ≫
          (homotopySquareMap φ' φ'' integerPredecessorWitness u'₀ v'₀ h').f j +
        (endpointPastedCofiberMap φ φ' h a b integerPredecessorWitness).f i ≫
          (endpointPastingCofiberHomotopy φ' φ'' h' a' b').hom i j := by
  simp only [endpointPastingHorizontalHomotopy, Homotopy.comp,
    Homotopy.trans_hom, Homotopy.compRight_hom, Homotopy.compLeft_hom]

/-- The shifted diagonal is the negative of the native composite left
endpoint homotopy. -/
lemma endpointPastingHorizontalHomotopy_inl_fst (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel j i) :
    inlX φ (i - 1) i (integerDownRel i) ≫
        (endpointPastingHorizontalHomotopy φ φ' φ'' h h' a b a' b').hom i j ≫
          fstX φ'' j (j - 1) (integerDownRel j) =
      -(a.comp a').hom (i - 1) (j - 1) := by
  rw [endpointPastingHorizontalHomotopy_hom]
  simp only [comp_add, add_comp, Category.assoc,
    inlX_endpointPastingCofiberHomotopy_hom_assoc φ φ' h a b i j hij,
    inlX_homotopySquareMap_f_fstX, endpointPastedCofiberMap,
    inlX_homotopySquareMap_f_assoc,
    inlX_endpointPastingCofiberHomotopy_hom_assoc φ' φ'' h' a' b' i j hij,
    inrX_endpointPastingCofiberHomotopy_hom_assoc φ' φ'' h' a' b' i j hij,
    inlX_fstX, inrX_fstX, comp_id, comp_zero, zero_comp,
    neg_comp, comp_neg, add_zero, zero_add, Homotopy.comp,
    Homotopy.trans_hom, Homotopy.compRight_hom, Homotopy.compLeft_hom, neg_add]

/-- The unshifted diagonal is the native composite right endpoint homotopy. -/
lemma endpointPastingHorizontalHomotopy_inr_snd (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel j i) :
    inrX φ i ≫
        (endpointPastingHorizontalHomotopy φ φ' φ'' h h' a b a' b').hom i j ≫
          sndX φ'' j =
      (b.comp b').hom i j := by
  rw [endpointPastingHorizontalHomotopy_hom]
  simp only [comp_add, add_comp, Category.assoc,
    inrX_endpointPastingCofiberHomotopy_hom_assoc φ φ' h a b i j hij,
    inrX_homotopySquareMap_f_assoc, endpointPastedCofiberMap,
    inrX_endpointPastingCofiberHomotopy_hom_assoc φ' φ'' h' a' b' i j hij,
    inrX_sndX, comp_id, Homotopy.comp, Homotopy.trans_hom,
    Homotopy.compRight_hom, Homotopy.compLeft_hom]

/-- The unshifted-to-shifted cross entry of the horizontal homotopy is zero. -/
lemma endpointPastingHorizontalHomotopy_inr_fst (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel j i) :
    inrX φ i ≫
        (endpointPastingHorizontalHomotopy φ φ' φ'' h h' a b a' b').hom i j ≫
          fstX φ'' j (j - 1) (integerDownRel j) = 0 := by
  rw [endpointPastingHorizontalHomotopy_hom]
  simp only [comp_add, add_comp, Category.assoc,
    inrX_endpointPastingCofiberHomotopy_hom_assoc φ φ' h a b i j hij,
    inrX_homotopySquareMap_f_assoc, endpointPastedCofiberMap,
    inrX_endpointPastingCofiberHomotopy_hom_assoc φ' φ'' h' a' b' i j hij,
    inrX_fstX, comp_zero, zero_comp, add_zero]

/-- The other cross entry retains both secondary terms: the pasted first
square followed by b', minus a followed by the original second square. -/
lemma endpointPastingHorizontalHomotopy_inl_snd (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel j i) :
    inlX φ (i - 1) i (integerDownRel i) ≫
        (endpointPastingHorizontalHomotopy φ φ' φ'' h h' a b a' b').hom i j ≫
          sndX φ'' j =
      (endpointPastedHomotopy φ φ' h a b).hom (i - 1) i ≫ b'.hom i j -
        a.hom (i - 1) (j - 1) ≫ h'.hom (j - 1) j := by
  rw [endpointPastingHorizontalHomotopy_hom]
  simp only [comp_add, add_comp, Category.assoc,
    inlX_endpointPastingCofiberHomotopy_hom_assoc φ φ' h a b i j hij,
    inlX_homotopySquareMap_f_sndX, endpointPastedCofiberMap,
    inlX_homotopySquareMap_f_assoc,
    inlX_endpointPastingCofiberHomotopy_hom_assoc φ' φ'' h' a' b' i j hij,
    inrX_endpointPastingCofiberHomotopy_hom_assoc φ' φ'' h' a' b' i j hij,
    inlX_sndX, inrX_sndX, comp_id, comp_zero, zero_comp,
    neg_comp, comp_neg, add_zero, zero_add, sub_eq_add_neg]
  abel

end HomologicalComplex.homotopyCofiber
