/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.OrdinaryCoefficientHomotopyRetraction
public import MathlibExtTest.CategoryTheory.Abelian.IntegralModFourInjectiveCoefficientControls

/-!
# The doubled coefficient model has no homotopy retraction

The actual order-four model contains an ordinary cocycle class whose
double image is nonzero and whose next double image is zero. Thus the
original doubled cochain map cannot have a homotopy left inverse.
This uses the published integral class and native model; no new extension,
model or comparison factory is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open CochainComplex.HomComplex
open IntegralModFourInjectiveCoefficientControls

namespace ModFourNoCoefficientHomotopyRetraction

/-- The original doubled model map has no homotopy left inverse. -/
lemma doubleModelMap_no_homotopy_left_inverse :
    ¬ ∃ r : model ⟶ model, Nonempty (Homotopy (doubleModelMap ≫ r) (𝟙 model)) := by
  rintro ⟨r, H⟩
  obtain ⟨H⟩ := H
  obtain ⟨z, _, _, hnonzero, hzero⟩ := exists_order_four_model_coefficient_cocycle
  apply hnonzero
  exact (CohomologyClass.coefficient_homotopy_retraction_class_zero_iff
    doubleModelMap r H (z.postcomp doubleModelMap)).1 hzero

/-- In particular the original doubled map cannot be the forward map of a homotopy equivalence. -/
lemma doubleModelMap_no_homotopyEquivalence :
    ¬ ∃ E : HomotopyEquiv model model, E.hom = doubleModelMap := by
  rintro ⟨E, hE⟩
  apply doubleModelMap_no_homotopy_left_inverse
  refine ⟨E.inv, ?_⟩
  have H := E.homotopyHomInvId
  rw [hE] at H
  exact ⟨H⟩

end ModFourNoCoefficientHomotopyRetraction
