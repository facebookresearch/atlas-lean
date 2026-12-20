/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.DualNumberOriginalCochainModel

/-!
# Exact faithful coefficients create a contracting homotopy

The existing scalar restriction from dual-number modules to vector spaces
is exact and faithful, and is not full. Its original section gives a native
splitting of the mapped short exact row. The splitting supplies an explicit
contracting homotopy for the mapped three-term complex.

Thus an original nonzero ordinary identity class becomes zero. The source
and target complexes are original data; no K-injective or K-projective
assumption is made.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open CochainComplex.HomComplex
open MathlibExtTest.DualNumberNativeScalarRestrictionSequence
open DualNumberOriginalCochainModel
open scoped ZeroObject

namespace DualNumberMappedContractibility

/-- The existing scalar-restriction coefficient functor is additive. -/
instance restrictionAdditive : scalarRestriction.Additive := by
  dsimp [scalarRestriction]
  infer_instance

/-- The original mapped row has the splitting induced by its actual section. -/
def mappedSplitting : (originalSequence.map scalarRestriction).Splitting :=
  ShortComplex.Splitting.ofExactOfSection (originalSequence.map scalarRestriction)
    restrictedSequence_shortExact_and_section.1.exact restrictedSection
    restrictedSection_projection restrictedSequence_shortExact_and_section.1.mono_f

/-- The mapped complex is obtained through the original additive coefficient functor. -/
abbrev mappedComplex : CochainComplex (ModuleCat.{0} k) ℤ :=
  (scalarRestriction.mapHomologicalComplex (.up ℤ)).obj complex

/-- The retraction and section are the two nonzero contracting components. -/
def contractionComponent (i j : ℤ) : mappedComplex.X i ⟶ mappedComplex.X j := by
  by_cases hi : i = 1
  · subst i
    by_cases hj : j = 0
    · subst j
      simpa [mappedComplex, complex, object, originalSequence] using mappedSplitting.r
    · exact 0
  · by_cases hi' : i = 2
    · subst i
      by_cases hj : j = 1
      · subst j
        simpa [mappedComplex, complex, object, originalSequence] using mappedSplitting.s
      · exact 0
    · exact 0

/-- All other contracting components satisfy the native complex-shape condition. -/
lemma contractionComponent_zero (i j : ℤ) (h : ¬ (ComplexShape.up ℤ).Rel j i) :
    contractionComponent i j = 0 := by
  by_cases hi : i = 1
  · subst i
    by_cases hj : j = 0
    · subst j
      exact False.elim (h (by simp))
    · simp [contractionComponent, hj]
  · by_cases hi' : i = 2
    · subst i
      by_cases hj : j = 1
      · subst j
        exact False.elim (h (by simp))
      · simp [contractionComponent, hi, hj]
    · simp [contractionComponent, hi, hi']

private lemma restriction_zero_isZero : IsZero (scalarRestriction.obj (0 : C)) := by
  rw [IsZero.iff_id_eq_zero, ← scalarRestriction.map_id,
    (isZero_zero C).eq_zero_of_src (𝟙 (0 : C)), scalarRestriction.map_zero]

/-- The actual splitting gives a contracting homotopy of the mapped complex. -/
def mappedContraction : Homotopy (𝟙 mappedComplex) 0 where
  hom := contractionComponent
  zero := contractionComponent_zero
  comm i := by
    rw [dNext_eq contractionComponent (show (ComplexShape.up ℤ).Rel i (i + 1) by simp),
      prevD_eq contractionComponent (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)]
    by_cases h0 : i = 0
    · subst i
      simpa [mappedComplex, complex, object, differential, contractionComponent,
        originalSequence, CochainComplex.of.d] using mappedSplitting.f_r.symm
    · by_cases h1 : i = 1
      · subst i
        simpa [mappedComplex, complex, object, differential, contractionComponent,
          originalSequence, CochainComplex.of.d, add_comm] using mappedSplitting.id.symm
      · by_cases h2 : i = 2
        · subst i
          simpa [mappedComplex, complex, object, differential, contractionComponent,
            originalSequence, CochainComplex.of.d] using mappedSplitting.s_g.symm
        · have hz : IsZero (mappedComplex.X i) := by
            simpa [mappedComplex, complex, object, h0, h1, h2] using restriction_zero_isZero
          exact hz.eq_of_src _ _

/-- The mapped ordinary identity cocycle class is zero. -/
lemma mapped_identity_cocycle_class_eq_zero :
    CohomologyClass.mk (Cocycle.ofHom (𝟙 mappedComplex)) = 0 := by
  apply (CohomologyClass.mk_eq_zero_iff _).2
  apply (mem_coboundaries_iff _ (-1) (by omega)).2
  refine ⟨Cochain.ofHomotopy mappedContraction, ?_⟩
  change δ (-1) 0 (Cochain.ofHomotopy mappedContraction) = Cochain.ofHom (𝟙 mappedComplex)
  simp only [δ_ofHomotopy, Cochain.ofHom_zero, sub_zero]

/-- The identity cochain is the actual additive image of its original identity cochain. -/
lemma identity_cochain_coefficient_image :
    (Cochain.ofHom (𝟙 complex)).map scalarRestriction = Cochain.ofHom (𝟙 mappedComplex) := by
  rw [Cochain.map_ofHom, Functor.map_id]

/-- Exact faithful nonfull coefficients can kill a nonzero ordinary cocycle class. -/
lemma exact_faithful_nonfull_ordinary_class_loss :
    PreservesFiniteLimits scalarRestriction ∧ PreservesFiniteColimits scalarRestriction ∧
      scalarRestriction.Faithful ∧ ¬ scalarRestriction.Full ∧
      CohomologyClass.mk (Cocycle.ofHom (𝟙 complex)) ≠ 0 ∧
      CohomologyClass.mk (Cocycle.ofHom (𝟙 mappedComplex)) = 0 := by
  obtain ⟨hlim, hcolim, hfaithful, hfull⟩ := scalarRestriction_exact_faithful_nonfull
  exact ⟨hlim, hcolim, hfaithful, hfull, identity_cocycle_class_ne_zero,
    mapped_identity_cocycle_class_eq_zero⟩

end DualNumberMappedContractibility
