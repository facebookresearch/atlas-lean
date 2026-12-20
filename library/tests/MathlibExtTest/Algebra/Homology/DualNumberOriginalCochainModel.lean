/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.DualNumberNativeScalarRestrictionSequence
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import Lean.Elab.Tactic.Omega

/-!
# The original dual-number cochain model

The existing nonsplit dual-number extension gives the three-term cochain
complex M → P → M in degrees zero, one and two. Its identity is not
null-homotopic: the degree-two component of any contracting homotopy would
give an original module section of P → M.

Consequently the ordinary degree-zero cocycle class of the identity is
nonzero. The construction uses the native cochain-complex and homotopy
constructors and reuses the original extension data.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open CochainComplex.HomComplex
open MathlibExtTest.DualNumberNativeScalarRestrictionSequence
open scoped ZeroObject

namespace DualNumberOriginalCochainModel

/-- The three original terms occupy degrees zero, one and two. -/
def object (i : ℤ) : C :=
  if i = 0 then M else if i = 1 then P else if i = 2 then M else 0

/-- The two original extension maps are the only nonzero differentials. -/
def differential (i : ℤ) : object i ⟶ object (i + 1) := by
  by_cases h0 : i = 0
  · subst i
    simpa [object] using inclusion
  · by_cases h1 : i = 1
    · subst i
      simpa [object] using projection
    · exact 0

/-- The original short exact row is regarded as an integer-indexed cochain complex. -/
def complex : CochainComplex C ℤ :=
  CochainComplex.of object differential (by
    intro i
    by_cases h0 : i = 0
    · subst i
      simpa [differential, object, originalSequence] using originalSequence.zero
    · by_cases h1 : i = 1
      · subst i
        simp [differential]
      · have hd : differential i = 0 := by simp [differential, h0, h1]
        rw [hd, zero_comp])

/-- The original identity has no contracting homotopy. -/
lemma identity_not_null_homotopic : ¬ Nonempty (Homotopy (𝟙 complex) 0) := by
  rintro ⟨H⟩
  apply original_projection_no_section
  refine ⟨H.hom 2 1, ?_⟩
  have h := H.comm 2
  rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel 2 3 by simp),
    prevD_eq H.hom (show (ComplexShape.up ℤ).Rel 1 2 by simp)] at h
  simpa [complex, object, differential, CochainComplex.of.d] using h.symm

/-- The ordinary cohomology class of the original identity is nonzero. -/
lemma identity_cocycle_class_ne_zero :
    CohomologyClass.mk (Cocycle.ofHom (𝟙 complex)) ≠ 0 := by
  intro h
  obtain ⟨b, hb⟩ :=
    (mem_coboundaries_iff (Cocycle.ofHom (𝟙 complex)) (-1) (by omega)).1
      ((CohomologyClass.mk_eq_zero_iff _).1 h)
  change δ (-1) 0 b = Cochain.ofHom (𝟙 complex) at hb
  apply identity_not_null_homotopic
  refine ⟨(Cochain.equivHomotopy (𝟙 complex) 0).symm ⟨b, ?_⟩⟩
  simpa only [Cochain.ofHom_zero, add_zero] using hb.symm

end DualNumberOriginalCochainModel
