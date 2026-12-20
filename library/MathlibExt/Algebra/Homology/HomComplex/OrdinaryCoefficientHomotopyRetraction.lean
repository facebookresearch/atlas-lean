/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.OrdinaryCoefficientHomotopyEquivalence

/-!
# One-sided coefficient homotopy retractions

An original coefficient map with a homotopy left inverse reflects
ordinary class equality. Only the original retraction homotopy is needed;
the other inverse law and all K-projective or K-injective conditions are
absent. A class killed by the original coefficient is therefore zero.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace CochainComplex.HomComplex.CohomologyClass

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {P J L : CochainComplex C ℤ} {n : ℤ}

private lemma postcomp_comp (z : Cocycle P J n) (h : J ⟶ L) (r : L ⟶ J) :
    (z.postcomp h).postcomp r = z.postcomp (h ≫ r) := by
  apply Subtype.ext
  apply Cochain.ext
  intro p q hpq
  simp only [Cocycle.postcomp_coe, Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
    HomologicalComplex.comp_f, assoc]

private lemma postcomp_id (z : Cocycle P J n) : z.postcomp (𝟙 J) = z := by
  apply Subtype.ext
  exact Cochain.comp_id _

/-- The actual one-sided inverse returns every original ordinary class. -/
lemma coefficient_homotopy_retraction_class (h : J ⟶ L) (r : L ⟶ J)
    (H : Homotopy (h ≫ r) (𝟙 J)) (z : Cocycle P J n) :
    mk ((z.postcomp h).postcomp r) = mk z := by
  rw [postcomp_comp]
  simpa only [postcomp_id] using cocycle_postcomp_homotopy_class z (h ≫ r) (𝟙 J) H

/-- An actual homotopy left inverse reflects ordinary class equality. -/
lemma coefficient_homotopy_retraction_class_eq_iff (h : J ⟶ L) (r : L ⟶ J)
    (H : Homotopy (h ≫ r) (𝟙 J)) (z z' : Cocycle P J n) :
    mk (z.postcomp h) = mk (z'.postcomp h) ↔ mk z = mk z' := by
  constructor
  · intro hz
    have hr := postcomp_class_eq_of_class_eq (z.postcomp h) (z'.postcomp h) r hz
    simpa only [coefficient_homotopy_retraction_class h r H] using hr
  · exact postcomp_class_eq_of_class_eq z z' h

/-- A class killed by a coefficient with an actual homotopy left inverse was already zero. -/
lemma coefficient_homotopy_retraction_class_zero_iff (h : J ⟶ L) (r : L ⟶ J)
    (H : Homotopy (h ≫ r) (𝟙 J)) (z : Cocycle P J n) :
    mk (z.postcomp h) = 0 ↔ mk z = 0 := by
  have hz : (0 : Cocycle P J n).postcomp h = 0 := by
    apply Subtype.ext
    exact Cochain.zero_comp _ _
  simpa only [hz, mk_zero] using coefficient_homotopy_retraction_class_eq_iff h r H z 0

end CochainComplex.HomComplex.CohomologyClass
