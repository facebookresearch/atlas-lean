/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.OrdinaryCoefficientHomotopyEquivalence
public import MathlibExtTest.Algebra.Homology.DualNumberNilpotentQuasiIso

/-!
# A quasi-isomorphic coefficient map loses an ordinary class

The actual epsilon map of the original dual-number complex is a
quasi-isomorphism and is null-homotopic. Postcomposition therefore sends
the nonzero ordinary identity class to the zero class. The displayed
complexes are not K-projective or K-injective; those facts are proved in
the original model-property client rather than supplied as assumptions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open CochainComplex.HomComplex
open DualNumberOriginalCochainModel DualNumberNilpotentQuasiIso

namespace QuasiIsoCoefficientOrdinaryClassLoss

private lemma postcomp_zero (z : Cocycle complex complex (0 : ℤ)) :
    z.postcomp (0 : complex ⟶ complex) = 0 := by
  apply Subtype.ext
  change (z : Cochain complex complex 0).comp (Cochain.ofHom 0) (add_zero 0) = 0
  rw [Cochain.ofHom_zero, Cochain.comp_zero]

/-- Two distinct original classes have the same image under the actual epsilon quasi-isomorphism. -/
lemma exists_distinct_ordinary_classes_with_same_quasiIso_image :
    QuasiIso epsilonMap ∧
      ∃ z z' : Cocycle complex complex (0 : ℤ),
        CohomologyClass.mk z ≠ CohomologyClass.mk z' ∧
          CohomologyClass.mk (z.postcomp epsilonMap) =
            CohomologyClass.mk (z'.postcomp epsilonMap) := by
  refine ⟨epsilonMap_quasiIso, Cocycle.ofHom (𝟙 complex), 0, ?_, ?_⟩
  · simpa only [CohomologyClass.mk_zero] using identity_cocycle_class_ne_zero
  · have h := CohomologyClass.cocycle_postcomp_homotopy_class
      (Cocycle.ofHom (𝟙 complex)) epsilonMap 0 epsilonHomotopy
    have hz : (0 : Cocycle complex complex (0 : ℤ)).postcomp epsilonMap = 0 := by
      apply Subtype.ext
      exact Cochain.zero_comp _ _
    simpa only [postcomp_zero, hz, CohomologyClass.mk_zero] using h

end QuasiIsoCoefficientOrdinaryClassLoss
