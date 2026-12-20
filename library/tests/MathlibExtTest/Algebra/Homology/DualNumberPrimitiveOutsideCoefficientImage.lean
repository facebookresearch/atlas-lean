/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.FaithfulKnownPrimitiveReflection
public import MathlibExtTest.Algebra.Homology.DualNumberMappedContractibility

/-!
# The actual contraction primitive is outside the coefficient image

The mapped contraction has an explicit homotopy cochain. If that cochain
were the additive image of an original cochain, faithfulness would reflect
its differential equation and contract the original nonsplit complex.
Thus this particular target primitive is outside the source cochain image
and is nonzero.

This locates the failure of primitive-existence reflection in actual
cochain data, under the existing exact faithful nonfull scalar restriction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CochainComplex.HomComplex
open MathlibExtTest.DualNumberNativeScalarRestrictionSequence
open DualNumberOriginalCochainModel DualNumberMappedContractibility

namespace DualNumberPrimitiveOutsideCoefficientImage

/-- The actual mapped contraction primitive has no original cochain preimage. -/
lemma contraction_primitive_no_original_preimage (b : Cochain complex complex (-1)) :
    b.map scalarRestriction ≠ Cochain.ofHomotopy mappedContraction := by
  intro hb
  obtain ⟨_, _, hfaithful, _⟩ := scalarRestriction_exact_faithful_nonfull
  letI : scalarRestriction.Faithful := hfaithful
  have hz : δ (-1) 0 (Cochain.ofHomotopy mappedContraction) =
      (Cocycle.ofHom (𝟙 complex) : Cochain complex complex 0).map scalarRestriction := by
    change δ (-1) 0 (Cochain.ofHomotopy mappedContraction) =
      (Cochain.ofHom (𝟙 complex)).map scalarRestriction
    rw [δ_ofHomotopy, Cochain.ofHom_zero, sub_zero, Cochain.map_ofHom, Functor.map_id]
  have h := original_primitive_of_explicit_target_preimage scalarRestriction b
    (Cocycle.ofHom (𝟙 complex)) (Cochain.ofHomotopy mappedContraction) hb hz
  apply identity_cocycle_class_ne_zero
  apply (CohomologyClass.mk_eq_zero_iff _).2
  exact (mem_coboundaries_iff _ (-1) (by omega)).2 ⟨b, h⟩

/-- The target primitive is outside the actual native cochain coefficient range. -/
lemma contraction_primitive_not_in_coefficient_range :
    Cochain.ofHomotopy mappedContraction ∉ Set.range
      (fun b : Cochain complex complex (-1) ↦ b.map scalarRestriction) := by
  rintro ⟨b, hb⟩
  exact contraction_primitive_no_original_preimage b hb

/-- In particular the actual target contraction primitive is nonzero. -/
lemma contraction_primitive_ne_zero : Cochain.ofHomotopy mappedContraction ≠ 0 := by
  intro h
  apply contraction_primitive_no_original_preimage (0 : Cochain complex complex (-1))
  simpa only [Cochain.map_zero] using h.symm

end DualNumberPrimitiveOutsideCoefficientImage
