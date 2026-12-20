/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.DualNumberModelHypothesisLimits
public import Mathlib.Algebra.Homology.Linear

/-!
# A nonzero nilpotent quasi-isomorphism in the original complex

Multiplication by epsilon is a nonzero square-zero map of the original
acyclic dual-number complex. Its actual primitive uses the original
projection P → M in one contracting component. Hence the map is
null-homotopic, but cannot be a homotopy equivalence because the original
complex is not contractible.

After the actual exact faithful nonfull scalar restriction, the same
map does belong to a native homotopy equivalence. Its inverse can be zero
because the mapped complex has an earned contraction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open CochainComplex.HomComplex
open MathlibExtTest.DualNumberNativeScalarRestrictionSequence
open DualNumberOriginalCochainModel DualNumberMappedContractibility
open DualNumberModelHypothesisLimits
open scoped ZeroObject

namespace DualNumberNilpotentQuasiIso

private instance : Fintype R := inferInstanceAs (Fintype (k × k))
private instance : DecidableEq R := inferInstanceAs (DecidableEq (k × k))

/-- Epsilon acts by zero on the original quotient module. -/
lemma epsilon_quotient_zero : (epsilon • 𝟙 M : M ⟶ M) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (by decide : ∀ y : M, epsilon • y = 0) x

/-- Epsilon acts on the middle object through the two original extension maps. -/
lemma epsilon_middle_projection_inclusion :
    (epsilon • 𝟙 P : P ⟶ P) = projection ≫ inclusion := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (by decide : ∀ y : R, epsilon * y = inclusion (projection y)) x

/-- The actual scalar epsilon gives an original cochain-complex map. -/
def epsilonMap : complex ⟶ complex := epsilon • 𝟙 complex

/-- The original epsilon map is nonzero on the original middle object. -/
lemma epsilonMap_ne_zero : epsilonMap ≠ 0 := by
  intro h
  have hf := congrArg (fun f : complex ⟶ complex ↦ f.f 1) h
  have hm : (epsilon • 𝟙 P : P ⟶ P) = 0 := by
    simpa [epsilonMap, complex, object, HomologicalComplex.smul_f_apply] using hf
  have hx := congrArg (fun f : P ⟶ P ↦ f.hom (1 : R)) hm
  have he : epsilon = 0 := by simpa using hx
  exact (by decide : epsilon ≠ 0) he

/-- The scalar epsilon map is square-zero as an original cochain-complex map. -/
lemma epsilonMap_square : epsilonMap ≫ epsilonMap = 0 := by
  have he : epsilon * epsilon = (0 : R) := by decide
  simp only [epsilonMap, Linear.smul_comp, Linear.comp_smul, id_comp,
    smul_smul, he, zero_smul]

/-- The original nilpotent map is not an isomorphism. -/
lemma epsilonMap_not_isIso : ¬ IsIso epsilonMap := by
  intro h
  letI : IsIso epsilonMap := h
  apply epsilonMap_ne_zero
  apply (cancel_epi epsilonMap).1
  simpa only [comp_zero] using epsilonMap_square

/-- One original projection component supplies the native epsilon homotopy. -/
def epsilonComponent (i j : ℤ) : complex.X i ⟶ complex.X j := by
  by_cases hi : i = 1
  · subst i
    by_cases hj : j = 0
    · subst j
      exact projection
    · exact 0
  · exact 0

/-- All other epsilon-homotopy components satisfy the native shape condition. -/
lemma epsilonComponent_zero (i j : ℤ) (h : ¬ (ComplexShape.up ℤ).Rel j i) :
    epsilonComponent i j = 0 := by
  by_cases hi : i = 1
  · subst i
    by_cases hj : j = 0
    · subst j
      exact False.elim (h (by simp))
    · simp [epsilonComponent, hj]
  · simp [epsilonComponent, hi]

/-- The actual scalar epsilon map is null-homotopic in the original model. -/
def epsilonHomotopy : Homotopy epsilonMap 0 where
  hom := epsilonComponent
  zero := epsilonComponent_zero
  comm i := by
    rw [dNext_eq epsilonComponent (show (ComplexShape.up ℤ).Rel i (i + 1) by simp),
      prevD_eq epsilonComponent (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)]
    by_cases h0 : i = 0
    · subst i
      simpa [epsilonMap, complex, object, differential, epsilonComponent,
        CochainComplex.of.d, HomologicalComplex.smul_f_apply,
        epsilon_quotient_zero, originalSequence] using originalSequence.zero.symm
    · by_cases h1 : i = 1
      · subst i
        simpa [epsilonMap, complex, object, differential, epsilonComponent,
          CochainComplex.of.d, HomologicalComplex.smul_f_apply] using
            epsilon_middle_projection_inclusion
      · by_cases h2 : i = 2
        · subst i
          simp [epsilonMap, complex, object, differential, epsilonComponent,
            CochainComplex.of.d, HomologicalComplex.smul_f_apply, epsilon_quotient_zero]
        · have hz : IsZero (complex.X i) := by
            simpa [complex, object, h0, h1, h2] using isZero_zero C
          exact hz.eq_of_src _ _

/-- Acyclicity makes this original noninvertible nilpotent map a quasi-isomorphism. -/
lemma epsilonMap_quasiIso : QuasiIso epsilonMap := by
  constructor
  intro i
  exact (HomologicalComplex.quasiIsoAt_iff_exactAt epsilonMap i
    (original_complex_acyclic i)).2 (original_complex_acyclic i)

/-- Its ordinary zero-degree cocycle class is zero through the actual primitive. -/
lemma epsilonMap_cocycle_class_zero : CohomologyClass.mk (Cocycle.ofHom epsilonMap) = 0 := by
  apply (CohomologyClass.mk_eq_zero_iff _).2
  apply (mem_coboundaries_iff _ (-1) (by omega)).2
  refine ⟨Cochain.ofHomotopy epsilonHomotopy, ?_⟩
  change δ (-1) 0 (Cochain.ofHomotopy epsilonHomotopy) = Cochain.ofHom epsilonMap
  simp only [δ_ofHomotopy, Cochain.ofHom_zero, sub_zero]

/-- The original quasi-isomorphism cannot belong to a homotopy equivalence. -/
lemma epsilonMap_not_homotopyEquivalence :
    ¬ ∃ E : HomotopyEquiv complex complex, E.hom = epsilonMap := by
  rintro ⟨E, hE⟩
  have H := E.homotopyHomInvId.symm
  rw [hE] at H
  have H' := H.trans (epsilonHomotopy.compRight E.inv)
  apply identity_not_null_homotopic
  exact ⟨by simpa only [zero_comp] using H'⟩

/-- The actual mapped epsilon map belongs to a homotopy equivalence with inverse zero. -/
def mappedEpsilonEquivalence : HomotopyEquiv mappedComplex mappedComplex where
  hom := (scalarRestriction.mapHomologicalComplex (.up ℤ)).map epsilonMap
  inv := 0
  homotopyHomInvId := by
    simpa only [comp_zero] using mappedContraction.symm
  homotopyInvHomId := by
    simpa only [zero_comp] using mappedContraction.symm

end DualNumberNilpotentQuasiIso
