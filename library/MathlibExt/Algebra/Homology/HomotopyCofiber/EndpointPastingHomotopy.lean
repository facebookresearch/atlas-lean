/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.EndpointPastingMatrix

/-!
# The induced cofiber homotopy for endpoint pasting

The native null-homotopic map of the diagonal family (−a,b) is the difference
of the original and pasted cofiber maps. Its four matrix readers recover
the two endpoint differences and the signed square correction.
The native null homotopy therefore gives the actual homotopy between the
two cofiber maps.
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

/-- The native predecessor witness for integer chain complexes. -/
def integerPredecessorWitness : ∀ j : ℤ, ∃ i, (ComplexShape.down ℤ).Rel i j :=
  fun j => ⟨j + 1, rfl⟩

@[reassoc]
private lemma integer_inlX_d (n : ℤ) :
    inlX φ (n - 1) n (integerDownRel n) ≫
        (homotopyCofiber φ).d n (n - 1) =
      -F.d (n - 1) (n - 2) ≫
          inlX φ (n - 2) (n - 1) (by change n - 2 + 1 = n - 1; omega) +
        φ.f (n - 1) ≫ inrX φ (n - 1) := by
  simpa only [homotopyCofiber_d] using
    (inlX_d φ n (n - 1) (n - 2) (integerDownRel n)
      (by change n - 2 + 1 = n - 1; omega))

@[reassoc]
private lemma integer_d_fstX (n : ℤ) :
    (homotopyCofiber φ').d (n + 1) n ≫
        fstX φ' n (n - 1) (integerDownRel n) =
      -fstX φ' (n + 1) n (by change n + 1 = n + 1; rfl) ≫
        F'.d n (n - 1) := by
  simpa only [homotopyCofiber_d] using
    (d_fstX φ' (n + 1) n (n - 1)
      (by change n + 1 = n + 1; rfl) (integerDownRel n))

@[reassoc]
private lemma integer_d_sndX (n : ℤ) :
    (homotopyCofiber φ').d (n + 1) n ≫ sndX φ' n =
      fstX φ' (n + 1) n (by change n + 1 = n + 1; rfl) ≫ φ'.f n +
        sndX φ' (n + 1) ≫ G'.d (n + 1) n := by
  simpa only [homotopyCofiber_d] using
    (d_sndX φ' (n + 1) n (by change n + 1 = n + 1; rfl))

/-- The shifted diagonal reader of the null-homotopic map is u₀−u₁. -/
lemma endpointPastingNullMap_inl_fst (n : ℤ) :
    inlX φ (n - 1) n (integerDownRel n) ≫
        (endpointPastingNullMap φ φ' a b).f n ≫
          fstX φ' n (n - 1) (integerDownRel n) =
      u₀.f (n - 1) - u₁.f (n - 1) := by
  rw [endpointPastingNullMap_f, endpointLeftDifference (a := a) n]
  simp only [comp_add, add_comp, Category.assoc, integer_inlX_d_assoc,
    integer_d_fstX, integer_d_fstX_assoc,
    show (n - 1 : ℤ) - 1 = n - 2 by omega,
    show (n + 1 : ℤ) - 1 = n by omega,
    inlX_endpointPastingFamily, inlX_endpointPastingFamily_assoc,
    inrX_endpointPastingFamily, inrX_endpointPastingFamily_assoc,
    inlX_fstX, inlX_fstX_assoc, inrX_fstX, inrX_fstX_assoc,
    comp_zero, zero_comp, comp_id, id_comp, neg_comp, comp_neg,
    neg_neg, zero_add, add_zero]

/-- The unshifted diagonal reader of the null-homotopic map is v₀−v₁. -/
lemma endpointPastingNullMap_inr_snd (n : ℤ) :
    inrX φ n ≫ (endpointPastingNullMap φ φ' a b).f n ≫ sndX φ' n =
      v₀.f n - v₁.f n := by
  rw [endpointPastingNullMap_f, endpointRightDifference (b := b) n]
  simp only [comp_add, add_comp, Category.assoc, homotopyCofiber_d,
    inrX_d_assoc, integer_d_sndX, integer_d_sndX_assoc,
    show (n + 1 : ℤ) - 1 = n by omega,
    inrX_endpointPastingFamily, inrX_endpointPastingFamily_assoc,
    inrX_sndX, inrX_sndX_assoc, inrX_fstX, inrX_fstX_assoc,
    comp_id, id_comp, comp_zero, zero_comp, zero_add, add_zero]

/-- The opposite off-diagonal reader vanishes. -/
lemma endpointPastingNullMap_inr_fst (n : ℤ) :
    inrX φ n ≫ (endpointPastingNullMap φ φ' a b).f n ≫
        fstX φ' n (n - 1) (integerDownRel n) = 0 := by
  rw [endpointPastingNullMap_f]
  simp only [comp_add, add_comp, Category.assoc, homotopyCofiber_d,
    inrX_d_assoc, integer_d_fstX, integer_d_fstX_assoc,
    show (n + 1 : ℤ) - 1 = n by omega,
    inrX_endpointPastingFamily, inrX_endpointPastingFamily_assoc,
    inrX_fstX, inrX_fstX_assoc, comp_zero, zero_comp, add_zero]

/-- The shifted-to-unshifted reader is φ b−a φ', with both factors retained. -/
lemma endpointPastingNullMap_inl_snd (n : ℤ) :
    inlX φ (n - 1) n (integerDownRel n) ≫
        (endpointPastingNullMap φ φ' a b).f n ≫ sndX φ' n =
      φ.f (n - 1) ≫ b.hom (n - 1) n -
        a.hom (n - 1) n ≫ φ'.f n := by
  rw [endpointPastingNullMap_f]
  simp only [comp_add, add_comp, Category.assoc, integer_inlX_d_assoc,
    integer_d_sndX, integer_d_sndX_assoc,
    show (n - 1 : ℤ) - 1 = n - 2 by omega,
    show (n + 1 : ℤ) - 1 = n by omega,
    inlX_endpointPastingFamily, inlX_endpointPastingFamily_assoc,
    inrX_endpointPastingFamily, inrX_endpointPastingFamily_assoc,
    inlX_sndX, inlX_sndX_assoc, inrX_sndX, inrX_sndX_assoc,
    inlX_fstX, inlX_fstX_assoc, inrX_fstX, inrX_fstX_assoc,
    comp_id, id_comp, comp_zero, zero_comp, neg_comp, comp_neg,
    zero_add, add_zero, sub_eq_add_neg]

/-- The diagonal family produces exactly the difference of the original
and endpoint-pasted cofiber maps. -/
lemma endpointPastingNullMap_eq_difference :
    endpointPastingNullMap φ φ' a b =
      homotopySquareMap φ φ' integerPredecessorWitness u₀ v₀ h -
        endpointPastedCofiberMap φ φ' h a b integerPredecessorWitness := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.sub_f_apply]
  apply ext_from_X φ (n - 1) n (integerDownRel n)
  · apply ext_to_X φ' n (n - 1) (integerDownRel n)
    · simp only [comp_sub, sub_comp, Category.assoc,
        endpointPastingNullMap_inl_fst,
        inlX_homotopySquareMap_f_fstX, endpointPastedCofiberMap]
    · rw [endpointPastingNullMap_inl_snd]
      simp only [comp_sub, sub_comp, Category.assoc,
        inlX_homotopySquareMap_f_sndX, endpointPastedCofiberMap,
        endpointPastedHomotopy_hom]
      abel
  · apply ext_to_X φ' n (n - 1) (integerDownRel n)
    · simp only [comp_sub, sub_comp, Category.assoc,
        endpointPastingNullMap_inr_fst, inrX_homotopySquareMap_f_assoc,
        inrX_fstX, comp_zero, zero_comp, sub_self, endpointPastedCofiberMap]
    · simp only [comp_sub, sub_comp, Category.assoc,
        endpointPastingNullMap_inr_snd, inrX_homotopySquareMap_f_assoc,
        inrX_sndX, comp_id, endpointPastedCofiberMap]

/-- The actual induced homotopy between the two cofiber maps. It is obtained
from the native null homotopy of the diagonal family. -/
def endpointPastingCofiberHomotopy :
    Homotopy
      (homotopySquareMap φ φ' integerPredecessorWitness u₀ v₀ h)
      (endpointPastedCofiberMap φ φ' h a b integerPredecessorWitness) :=
  Homotopy.equivSubZero.symm
    ((Homotopy.ofEq (endpointPastingNullMap_eq_difference φ φ' h a b).symm).trans
      (Homotopy.nullHomotopy' (endpointPastingFamily φ φ' a b)))

end HomologicalComplex.homotopyCofiber
