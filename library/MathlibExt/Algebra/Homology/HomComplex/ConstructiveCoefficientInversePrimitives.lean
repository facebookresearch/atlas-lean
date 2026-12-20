/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.OrdinaryCoefficientHomotopyEquivalence

/-!
# Constructive primitives through an actual coefficient inverse

An actual homotopy inverse recovers a source primitive from a target
primitive. The recovered cochain is the target primitive postcomposed
with the inverse, corrected by the two native coefficient homotopies.
The formula works in every integer degree.

The same native homotopy gives an explicit primitive for the inverse
representative of any target class. No full functor, model property,
coefficient exactness or supplied comparison isomorphism is required.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace CochainComplex.HomComplex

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
  exact Cochain.comp_id _

/-- The two original coefficient homotopies give the explicit correction
for an inverse primitive. -/
lemma coefficient_inverse_primitive_formula (E : HomotopyEquiv J L)
    (z z' : Cocycle P J n) (b : Cochain P L (n - 1))
    (hb : δ (n - 1) n b = (z.postcomp E.hom - z'.postcomp E.hom : Cochain P L n)) :
    δ (n - 1) n
      (b.comp (Cochain.ofHom E.inv) (add_zero (n - 1)) -
        (z : Cochain P J n).comp (Cochain.ofHomotopy E.homotopyHomInvId) (by omega) +
        (z' : Cochain P J n).comp (Cochain.ofHomotopy E.homotopyHomInvId) (by omega)) =
          (z - z' : Cochain P J n) := by
  have hz : δ (n - 1) n
      ((z : Cochain P J n).comp (Cochain.ofHomotopy E.homotopyHomInvId) (by omega)) =
        ((z.postcomp E.hom).postcomp E.inv - z : Cochain P J n) := by
    simpa only [← postcomp_comp z E.hom E.inv, postcomp_id] using
      cocycle_postcomp_homotopy_primitive z (E.hom ≫ E.inv) (𝟙 J) E.homotopyHomInvId
  have hz' : δ (n - 1) n
      ((z' : Cochain P J n).comp (Cochain.ofHomotopy E.homotopyHomInvId) (by omega)) =
        ((z'.postcomp E.hom).postcomp E.inv - z' : Cochain P J n) := by
    simpa only [← postcomp_comp z' E.hom E.inv, postcomp_id] using
      cocycle_postcomp_homotopy_primitive z' (E.hom ≫ E.inv) (𝟙 J) E.homotopyHomInvId
  have hbi : δ (n - 1) n (b.comp (Cochain.ofHom E.inv) (add_zero (n - 1))) =
      ((z.postcomp E.hom).postcomp E.inv -
        (z'.postcomp E.hom).postcomp E.inv : Cochain P J n) := by
    rw [δ_comp_ofHom, hb]
    exact Cochain.sub_comp _ _ _ _
  rw [δ_add, δ_sub, hbi, hz, hz']
  abel

/-- An actual mapped class equality yields a source primitive by the displayed inverse formula. -/
lemma exists_constructive_inverse_class_primitive (E : HomotopyEquiv J L)
    (z z' : Cocycle P J n)
    (h : CohomologyClass.mk (z.postcomp E.hom) = CohomologyClass.mk (z'.postcomp E.hom)) :
    ∃ b : Cochain P L (n - 1),
      δ (n - 1) n b = (z.postcomp E.hom - z'.postcomp E.hom : Cochain P L n) ∧
        δ (n - 1) n
          (b.comp (Cochain.ofHom E.inv) (add_zero (n - 1)) -
            (z : Cochain P J n).comp (Cochain.ofHomotopy E.homotopyHomInvId) (by omega) +
            (z' : Cochain P J n).comp (Cochain.ofHomotopy E.homotopyHomInvId) (by omega)) =
              (z - z' : Cochain P J n) := by
  obtain ⟨b, hb⟩ := (mem_coboundaries_iff _ (n - 1) (by omega)).1
    ((CohomologyClass.mk_eq_mk_iff _ _).1 h)
  exact ⟨b, hb, coefficient_inverse_primitive_formula E z z' b hb⟩

/-- The native opposite coefficient homotopy is a primitive for the inverse representative. -/
lemma coefficient_inverse_representative_primitive (E : HomotopyEquiv J L)
    (z : Cocycle P L n) :
    δ (n - 1) n
      ((z : Cochain P L n).comp (Cochain.ofHomotopy E.homotopyInvHomId) (by omega)) =
        ((z.postcomp E.inv).postcomp E.hom - z : Cochain P L n) := by
  simpa only [← postcomp_comp z E.inv E.hom, postcomp_id] using
    cocycle_postcomp_homotopy_primitive z (E.inv ≫ E.hom) (𝟙 L) E.homotopyInvHomId

/-- Every target ordinary class has a representative with an actual inverse primitive. -/
lemma exists_class_representative_and_inverse_primitive (E : HomotopyEquiv J L)
    (x : CohomologyClass P L n) :
    ∃ z : Cocycle P L n, CohomologyClass.mk z = x ∧
      ∃ b : Cochain P L (n - 1),
        δ (n - 1) n b = ((z.postcomp E.inv).postcomp E.hom - z : Cochain P L n) := by
  obtain ⟨z, hz⟩ := CohomologyClass.mk_surjective x
  exact ⟨z, hz, (z : Cochain P L n).comp (Cochain.ofHomotopy E.homotopyInvHomId) (by omega),
    coefficient_inverse_representative_primitive E z⟩

end CochainComplex.HomComplex
