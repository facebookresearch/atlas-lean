/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.DualNumberAcyclicNoncontractible
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective

/-!
# Actual limits of model-property reflection

The original dual-number complex is acyclic and noncontractible. The native
definitions therefore rule out both K-projectivity and K-injectivity.
The mapped complex is homotopy equivalent to a zero object, so it has both
model properties. These are earned properties of the displayed complexes,
under the existing exact faithful nonfull scalar-restriction functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open MathlibExtTest.DualNumberNativeScalarRestrictionSequence
open DualNumberOriginalCochainModel DualNumberMappedContractibility
open DualNumberAcyclicNoncontractible
open scoped ZeroObject

namespace DualNumberModelHypothesisLimits

/-- The original complex is acyclic in the native exact-at-every-degree sense. -/
lemma original_complex_acyclic : complex.Acyclic := by
  letI : QuasiIso (0 : complex ⟶ (0 : CochainComplex C ℤ)) := original_zero_quasiIso
  intro i
  exact (HomologicalComplex.quasiIsoAt_iff_exactAt'
    (0 : complex ⟶ (0 : CochainComplex C ℤ)) i
    (HomologicalComplex.acyclic_of_isZero
      (isZero_zero (CochainComplex C ℤ)) i)).1 (by infer_instance)

/-- The actual original complex is not K-projective. -/
lemma original_not_kProjective : ¬ complex.IsKProjective := by
  intro h
  letI : complex.IsKProjective := h
  exact identity_not_null_homotopic
    (CochainComplex.IsKProjective.nonempty_homotopy_zero
      (𝟙 complex) original_complex_acyclic)

/-- The actual original complex is not K-injective. -/
lemma original_not_kInjective : ¬ complex.IsKInjective := by
  intro h
  letI : complex.IsKInjective := h
  exact identity_not_null_homotopic
    (CochainComplex.IsKInjective.nonempty_homotopy_zero
      (𝟙 complex) original_complex_acyclic)

/-- The mapped complex is K-projective by its actual homotopy equivalence to a zero object. -/
lemma mapped_isKProjective : mappedComplex.IsKProjective := by
  letI : ((scalarRestriction.mapHomologicalComplex (.up ℤ)).obj
      (0 : CochainComplex C ℤ)).IsKProjective :=
    { nonempty_homotopy_zero := fun f _ ↦
        ⟨Homotopy.ofEq (mappedZeroComplex_isZero.eq_of_src f 0)⟩ }
  exact mappedZeroEquivalence.symm.isKProjective

/-- The mapped complex is K-injective by the same actual zero-object comparison. -/
lemma mapped_isKInjective : mappedComplex.IsKInjective := by
  letI : ((scalarRestriction.mapHomologicalComplex (.up ℤ)).obj
      (0 : CochainComplex C ℤ)).IsKInjective :=
    { nonempty_homotopy_zero := fun f _ ↦
        ⟨Homotopy.ofEq (mappedZeroComplex_isZero.eq_of_tgt f 0)⟩ }
  exact mappedZeroEquivalence.symm.isKInjective

/-- Exact faithful scalar restriction does not reflect either of these two model properties. -/
lemma exact_faithful_nonfull_model_reflection_failure :
    scalarRestriction.Faithful ∧ ¬ scalarRestriction.Full ∧
      mappedComplex.IsKProjective ∧ mappedComplex.IsKInjective ∧
      ¬ complex.IsKProjective ∧ ¬ complex.IsKInjective := by
  obtain ⟨_, _, hfaithful, hfull⟩ := scalarRestriction_exact_faithful_nonfull
  exact ⟨hfaithful, hfull, mapped_isKProjective, mapped_isKInjective,
    original_not_kProjective, original_not_kInjective⟩

end DualNumberModelHypothesisLimits
