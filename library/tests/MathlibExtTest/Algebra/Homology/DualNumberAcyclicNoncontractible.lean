/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.DualNumberMappedContractibility
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Acyclicity and ordinary homotopy in the original model

The mapped contraction gives a homotopy equivalence to the mapped zero
complex. Native preservation and reflection of quasi-isomorphisms under
the actual exact faithful scalar restriction then show that the original
complex maps quasi-isomorphically to zero.

The original complex is nevertheless not contractible and retains its
nonzero ordinary identity class. Acyclicity therefore does not supply the
ordinary homotopy reflection missing from this nonfull coefficient functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open CochainComplex.HomComplex
open MathlibExtTest.DualNumberNativeScalarRestrictionSequence
open DualNumberOriginalCochainModel DualNumberMappedContractibility
open scoped ZeroObject

namespace DualNumberAcyclicNoncontractible

/-- The zero complex remains a zero object under the actual additive coefficient functor. -/
lemma mappedZeroComplex_isZero :
    IsZero ((scalarRestriction.mapHomologicalComplex (.up ℤ)).obj
      (0 : CochainComplex C ℤ)) := by
  rw [IsZero.iff_id_eq_zero,
    ← (scalarRestriction.mapHomologicalComplex (.up ℤ)).map_id, id_zero, Functor.map_zero]

/-- The mapped zero morphism belongs to an actual native homotopy equivalence. -/
def mappedZeroEquivalence : HomotopyEquiv mappedComplex
    ((scalarRestriction.mapHomologicalComplex (.up ℤ)).obj (0 : CochainComplex C ℤ)) where
  hom := (scalarRestriction.mapHomologicalComplex (.up ℤ)).map
    (0 : complex ⟶ (0 : CochainComplex C ℤ))
  inv := 0
  homotopyHomInvId := by
    simpa only [Functor.map_zero, zero_comp] using mappedContraction.symm
  homotopyInvHomId := Homotopy.ofEq (mappedZeroComplex_isZero.eq_of_src _ _)

/-- The original mapped zero morphism is a quasi-isomorphism. -/
lemma mapped_zero_quasiIso :
    QuasiIso ((scalarRestriction.mapHomologicalComplex (.up ℤ)).map
      (0 : complex ⟶ (0 : CochainComplex C ℤ))) := by
  change QuasiIso mappedZeroEquivalence.hom
  infer_instance

/-- The actual exact faithful scalar restriction reflects the zero quasi-isomorphism. -/
lemma original_zero_quasiIso : QuasiIso (0 : complex ⟶ (0 : CochainComplex C ℤ)) := by
  obtain ⟨hlim, hcolim, hfaithful, _⟩ := scalarRestriction_exact_faithful_nonfull
  letI : PreservesFiniteLimits scalarRestriction := hlim
  letI : PreservesFiniteColimits scalarRestriction := hcolim
  letI : scalarRestriction.Faithful := hfaithful
  letI : scalarRestriction.ReflectsIsomorphisms := by
    dsimp [scalarRestriction]
    infer_instance
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology
    (0 : complex ⟶ (0 : CochainComplex C ℤ)) scalarRestriction).1 mapped_zero_quasiIso

/-- The original acyclic complex has a nonzero ordinary identity class and no contraction. -/
lemma original_acyclic_noncontractible_identity :
    QuasiIso (0 : complex ⟶ (0 : CochainComplex C ℤ)) ∧
      ¬ Nonempty (Homotopy (𝟙 complex) 0) ∧
      CohomologyClass.mk (Cocycle.ofHom (𝟙 complex)) ≠ 0 := by
  exact ⟨original_zero_quasiIso, identity_not_null_homotopic, identity_cocycle_class_ne_zero⟩

end DualNumberAcyclicNoncontractible
