/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.DualNumberModelHypothesisLimits
public import MathlibExt.Algebra.Homology.HomComplex.OrdinaryZeroClassHomotopy

/-!
# All-integer shifts of the model-reflection failure

Every original shift retains failure of K-projectivity and K-injectivity.
Every mapped shift has an actual contracting homotopy. The canonical
coefficient-functor shift isomorphism transports that contraction to the
image of the original shifted complex.

The original identity class remains nonzero in each shifted model, while
its actual coefficient image has zero ordinary class. The comparison and
homotopies are native; no model-property hypothesis is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open CochainComplex.HomComplex
open MathlibExtTest.DualNumberNativeScalarRestrictionSequence
open DualNumberOriginalCochainModel DualNumberMappedContractibility
open DualNumberModelHypothesisLimits

namespace DualNumberShiftedModelReflectionFailure

/-- Native shifts preserve the original failure of K-projectivity. -/
lemma shifted_original_not_kProjective (a : ℤ) : ¬ (complex⟦a⟧).IsKProjective := by
  intro h
  exact original_not_kProjective ((CochainComplex.isKProjective_shift_iff complex a).1 h)

/-- Native shifts preserve the original failure of K-injectivity. -/
lemma shifted_original_not_kInjective (a : ℤ) : ¬ (complex⟦a⟧).IsKInjective := by
  intro h
  exact original_not_kInjective ((CochainComplex.isKInjective_shift_iff complex a).1 h)

/-- The mapped contraction is transported by the native integer-shift homotopy. -/
def mappedShiftContraction (a : ℤ) : Homotopy (𝟙 (mappedComplex⟦a⟧)) 0 := by
  simpa only [Functor.map_id, Functor.map_zero] using mappedContraction.shift a

/-- The actual functor shift comparison gives a contraction of the mapped original shift. -/
def imageShiftContraction (a : ℤ) :
    Homotopy (𝟙 ((scalarRestriction.mapHomologicalComplex (.up ℤ)).obj (complex⟦a⟧))) 0 := by
  let e := ((scalarRestriction.mapHomologicalComplex (.up ℤ)).commShiftIso a).app complex
  simpa only [assoc, comp_id, comp_zero, zero_comp, Iso.hom_inv_id] using
    ((mappedShiftContraction a).compLeft e.hom).compRight e.inv

/-- The original ordinary identity class remains nonzero in every integer shift. -/
lemma shifted_original_identity_class_ne_zero (a : ℤ) :
    CohomologyClass.mk (Cocycle.ofHom (𝟙 (complex⟦a⟧))) ≠ 0 := by
  intro h
  exact shifted_original_not_kProjective a
    (CohomologyClass.isKProjective_of_identity_class_eq_zero h)

/-- The actual coefficient-image ordinary identity class is zero in every integer shift. -/
lemma image_shift_identity_class_eq_zero (a : ℤ) :
    CohomologyClass.mk (Cocycle.ofHom
      (𝟙 ((scalarRestriction.mapHomologicalComplex (.up ℤ)).obj (complex⟦a⟧)))) = 0 := by
  exact (CohomologyClass.mk_ofHom_eq_zero_iff_homotopy _).2 ⟨imageShiftContraction a⟩

/-- The coefficient-image complex earns K-projectivity through its actual contraction. -/
lemma image_shift_isKProjective (a : ℤ) :
    ((scalarRestriction.mapHomologicalComplex (.up ℤ)).obj (complex⟦a⟧)).IsKProjective := by
  exact CohomologyClass.isKProjective_of_identity_class_eq_zero
    (image_shift_identity_class_eq_zero a)

/-- The same coefficient-image complex also earns K-injectivity. -/
lemma image_shift_isKInjective (a : ℤ) :
    ((scalarRestriction.mapHomologicalComplex (.up ℤ)).obj (complex⟦a⟧)).IsKInjective := by
  exact CohomologyClass.isKInjective_of_identity_class_eq_zero
    (image_shift_identity_class_eq_zero a)

end DualNumberShiftedModelReflectionFailure
