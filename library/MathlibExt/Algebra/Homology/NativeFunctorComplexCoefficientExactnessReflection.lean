/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexSequenceCoefficientNaturality

/-!
# Weak original coefficient components reflect intrinsic exactness

Actual coefficient components are epic on the original first degree
objects, isomorphisms on the middle degree objects, and monic on the
last degree objects. Native short-complex exactness transfer applies
to each original row. The intrinsic assembly criterion then reflects
exactness between the two coefficient-mapped sequences, without any
global coefficient preservation premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uJ vJ uD vD uE vE uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {ι : Type uI} {c : ComplexShape ι}
  {H K : D ⥤ E} [H.Additive] [K.Additive]
  (S : ShortComplex (J ⥤ HomologicalComplex D c)) (a : H ⟶ K)

local notation "Q" j i =>
  (S.map ((evaluation J (HomologicalComplex D c)).obj j)).map (eval D c i)
local notation "R" F => (Functor.whiskeringRight J D E).obj F
local notation "A" F =>
  (S.map functorToComplexOfFunctors).map ((R F).mapHomologicalComplex c)

/-- Weak original coefficient components transfer exactness of the one actual degree row. -/
theorem coefficient_originalDegree_exact_iff (j : J) (i : ι)
    [Epi (a.app ((S.X₁.obj j).X i))]
    [IsIso (a.app ((S.X₂.obj j).X i))]
    [Mono (a.app ((S.X₃.obj j).X i))] :
    ((Q j i).map H).Exact ↔ ((Q j i).map K).Exact :=
  CategoryTheory.ShortComplex.exact_iff_of_epi_of_isIso_of_mono ((Q j i).mapNatTrans a)

/-- Actual weak original component conditions earn exactness reflection for the
coefficient assembly. -/
theorem coefficient_ofFunctorShortComplex_exact_iff_of_components
    (h₁ : ∀ j : J, ∀ i : ι, Epi (a.app ((S.X₁.obj j).X i)))
    (h₂ : ∀ j : J, ∀ i : ι, IsIso (a.app ((S.X₂.obj j).X i)))
    (h₃ : ∀ j : J, ∀ i : ι, Mono (a.app ((S.X₃.obj j).X i))) :
    (A H).Exact ↔ (A K).Exact := by
  rw [coefficient_ofFunctorShortComplex_exact_iff,
    coefficient_ofFunctorShortComplex_exact_iff]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro i
  letI := h₁ j i
  letI := h₂ j i
  letI := h₃ j i
  exact coefficient_originalDegree_exact_iff S a j i

end HomologicalComplex
