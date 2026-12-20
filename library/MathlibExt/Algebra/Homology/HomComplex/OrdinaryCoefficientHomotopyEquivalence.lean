/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CocycleHomotopyClassTransport

/-!
# Ordinary classes under an actual coefficient homotopy equivalence

Postcomposition preserves equality of ordinary cocycle classes because
it transports an actual coboundary primitive. An actual homotopy inverse
then reflects equality and supplies a representative of every target class.
No K-projective, K-injective, derived-category or coefficient-exactness
hypothesis is needed.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace CochainComplex.HomComplex.CohomologyClass

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {P J L : CochainComplex C ℤ} {n : ℤ}

private lemma postcomp_comp (z : Cocycle P J n) (f : J ⟶ L)
    {M : CochainComplex C ℤ} (g : L ⟶ M) :
    (z.postcomp f).postcomp g = z.postcomp (f ≫ g) := by
  apply Subtype.ext
  apply Cochain.ext
  intro p q hpq
  simp only [Cocycle.postcomp_coe, Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
    HomologicalComplex.comp_f, assoc]

private lemma postcomp_id (z : Cocycle P J n) : z.postcomp (𝟙 J) = z := by
  apply Subtype.ext
  change (z : Cochain P J n).comp (Cochain.ofHom (𝟙 J)) (add_zero n) = _
  exact Cochain.comp_id _

/-- Postcomposition transports an actual primitive and therefore preserves class equality. -/
lemma postcomp_class_eq_of_class_eq (z z' : Cocycle P J n) (h : J ⟶ L)
    (hz : mk z = mk z') : mk (z.postcomp h) = mk (z'.postcomp h) := by
  rw [mk_eq_mk_iff] at hz ⊢
  obtain ⟨b, hb⟩ := (mem_coboundaries_iff (z - z') (n - 1) (by omega)).1 hz
  apply (mem_coboundaries_iff (z.postcomp h - z'.postcomp h) (n - 1) (by omega)).2
  refine ⟨b.comp (Cochain.ofHom h) (add_zero (n - 1)), ?_⟩
  rw [δ_comp_ofHom, hb]
  change ((z : Cochain P J n) - (z' : Cochain P J n)).comp
    (Cochain.ofHom h) (add_zero n) = _
  exact Cochain.sub_comp _ _ _ _

/-- The actual coefficient inverse returns each original ordinary class. -/
lemma coefficient_homotopyEquiv_class_left_inverse (E : HomotopyEquiv J L)
    (z : Cocycle P J n) : mk ((z.postcomp E.hom).postcomp E.inv) = mk z := by
  rw [postcomp_comp]
  have h := cocycle_postcomp_homotopy_class z (E.hom ≫ E.inv) (𝟙 J)
    E.homotopyHomInvId
  simpa only [postcomp_id] using h

/-- An actual coefficient homotopy equivalence reflects ordinary class equality. -/
lemma coefficient_homotopyEquiv_class_eq_iff (E : HomotopyEquiv J L)
    (z z' : Cocycle P J n) :
    mk (z.postcomp E.hom) = mk (z'.postcomp E.hom) ↔ mk z = mk z' := by
  constructor
  · intro h
    have h' := postcomp_class_eq_of_class_eq (z.postcomp E.hom) (z'.postcomp E.hom) E.inv h
    simpa only [coefficient_homotopyEquiv_class_left_inverse] using h'
  · exact postcomp_class_eq_of_class_eq z z' E.hom

/-- The actual inverse supplies a cocycle representative of every target ordinary class. -/
lemma coefficient_homotopyEquiv_class_representative (E : HomotopyEquiv J L)
    (z : Cocycle P L n) :
    ∃ w : Cocycle P J n, mk (w.postcomp E.hom) = mk z := by
  refine ⟨z.postcomp E.inv, ?_⟩
  exact coefficient_homotopyEquiv_class_left_inverse E.symm z

end CochainComplex.HomComplex.CohomologyClass
