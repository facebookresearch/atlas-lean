/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.EndpointPastingHomotopy

/-!
# Readers of the specified cofiber homotopy

The induced homotopy has shifted diagonal −a, unshifted diagonal b, and zero
cross terms. These are equations of the actual native homotopy data, not only
statements that its two endpoint maps become equal after a quotient.
The native degree support also gives zero components away from adjacent degrees.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits Preadditive HomologicalComplex

universe u v

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {F G F' G' : ChainComplex C ℤ}
  (φ : F ⟶ G) (φ' : F' ⟶ G')
  [HasHomotopyCofiber φ] [HasHomotopyCofiber φ']
  {u₀ u₁ : F ⟶ F'} {v₀ v₁ : G ⟶ G'}
  (h : Homotopy (φ ≫ v₀) (u₀ ≫ φ'))
  (a : Homotopy u₀ u₁) (b : Homotopy v₀ v₁)

/-- At a supported pair the induced homotopy is the diagonal matrix family. -/
lemma endpointPastingCofiberHomotopy_hom (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel j i) :
    (endpointPastingCofiberHomotopy φ φ' h a b).hom i j =
      endpointPastingFamily φ φ' a b i j hij := by
  simp [endpointPastingCofiberHomotopy, Homotopy.equivSubZero,
    Homotopy.ofEq, Homotopy.trans, Homotopy.nullHomotopy',
    Homotopy.nullHomotopy, hij]

/-- Components outside the chain homotopy degree support vanish. -/
lemma endpointPastingCofiberHomotopy_hom_eq_zero (i j : ℤ)
    (hij : ¬ (ComplexShape.down ℤ).Rel j i) :
    (endpointPastingCofiberHomotopy φ φ' h a b).hom i j = 0 :=
  (endpointPastingCofiberHomotopy φ φ' h a b).zero i j hij

/-- The full shifted input of the specified homotopy carries −a. -/
@[reassoc (attr := simp)]
lemma inlX_endpointPastingCofiberHomotopy_hom (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel j i) :
    inlX φ (i - 1) i (integerDownRel i) ≫
        (endpointPastingCofiberHomotopy φ φ' h a b).hom i j =
      (-a.hom (i - 1) (j - 1)) ≫
        inlX φ' (j - 1) j (integerDownRel j) := by
  rw [endpointPastingCofiberHomotopy_hom φ φ' h a b i j hij]
  exact inlX_endpointPastingFamily φ φ' a b i j hij

/-- The full unshifted input of the specified homotopy carries b. -/
@[reassoc (attr := simp)]
lemma inrX_endpointPastingCofiberHomotopy_hom (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel j i) :
    inrX φ i ≫ (endpointPastingCofiberHomotopy φ φ' h a b).hom i j =
      b.hom i j ≫ inrX φ' j := by
  rw [endpointPastingCofiberHomotopy_hom φ φ' h a b i j hij]
  exact inrX_endpointPastingFamily φ φ' a b i j hij

/-- The shifted diagonal reader recovers the negative left endpoint homotopy. -/
lemma endpointPastingCofiberHomotopy_inl_fst (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel j i) :
    inlX φ (i - 1) i (integerDownRel i) ≫
        (endpointPastingCofiberHomotopy φ φ' h a b).hom i j ≫
          fstX φ' j (j - 1) (integerDownRel j) =
      -a.hom (i - 1) (j - 1) := by
  simp only [inlX_endpointPastingCofiberHomotopy_hom_assoc φ φ' h a b i j hij,
    inlX_fstX, comp_id]

/-- The unshifted diagonal reader recovers the right endpoint homotopy. -/
lemma endpointPastingCofiberHomotopy_inr_snd (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel j i) :
    inrX φ i ≫ (endpointPastingCofiberHomotopy φ φ' h a b).hom i j ≫ sndX φ' j =
      b.hom i j := by
  simp only [inrX_endpointPastingCofiberHomotopy_hom_assoc φ φ' h a b i j hij,
    inrX_sndX, comp_id]

/-- The shifted input has no unshifted cross term in the induced homotopy. -/
lemma endpointPastingCofiberHomotopy_inl_snd (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel j i) :
    inlX φ (i - 1) i (integerDownRel i) ≫
        (endpointPastingCofiberHomotopy φ φ' h a b).hom i j ≫ sndX φ' j = 0 := by
  simp only [inlX_endpointPastingCofiberHomotopy_hom_assoc φ φ' h a b i j hij,
    inlX_sndX, comp_zero]

/-- The unshifted input has no shifted cross term in the induced homotopy. -/
lemma endpointPastingCofiberHomotopy_inr_fst (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel j i) :
    inrX φ i ≫ (endpointPastingCofiberHomotopy φ φ' h a b).hom i j ≫
        fstX φ' j (j - 1) (integerDownRel j) = 0 := by
  simp only [inrX_endpointPastingCofiberHomotopy_hom_assoc φ φ' h a b i j hij,
    inrX_fstX, comp_zero]

end HomologicalComplex.homotopyCofiber
