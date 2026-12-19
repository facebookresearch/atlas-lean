/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.FamilyHomologyIndexRetractCoverage
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Actual index retract coverage reflects family quasi-isomorphisms

For an original natural map of complex-valued functors, quasi-isomorphism
at every retract-covered index implies quasi-isomorphism at every index.
Apply native degree homology and its actual retract stability separately
in each degree. This retains all original complexes and differentials,
with no object-surjectivity, global faithful coefficient or expected
quasi-isomorphism model premise.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace HomologicalComplex

universe uK vK uJ vJ uD vD uI

variable {K : Type uK} [Category.{vK} K] {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type uI} {c : ComplexShape ι}
  (L : K ⥤ J) (cover : ∀ j : J, ∃ k : K, Nonempty (Retract j (L.obj k)))
  {F G : J ⥤ HomologicalComplex D c} (a : F ⟶ G)

include cover

/-- **Actual retract-covered quasi-isomorphisms reflect to every original family component.**
For L,cover,F,G,a, suppose a_Lk is a native quasi-isomorphism for every k.
Native retractArrowApp gives a_j as a retract of the selected component.
The existing quasi-isomorphism stability theorem gives QuasiIso a_j at
every j directly, retaining the original family and all complex degrees.

Source: derived here.
-/
theorem familyQuasiIso_of_index_retract_covered
    (h : ∀ k : K, QuasiIso (a.app (L.obj k))) :
    ∀ j : J, QuasiIso (a.app j) := by
  intro j
  obtain ⟨k, ⟨r⟩⟩ := cover j
  letI := h k
  exact quasiIso_of_retractArrow (a.retractArrowApp r)

/-- **The actual family quasi-isomorphism criterion is equivalent on a retract-covered index.**
For the same original family map, all original components are
quasi-isomorphisms exactly when all selected L(k) components are. The
forward implication evaluates the original statement; the reverse uses
native homology retract reflection without replacing any complex.

Source: derived here.
-/
theorem familyQuasiIso_iff_index_retract_covered :
    (∀ j : J, QuasiIso (a.app j)) ↔ ∀ k : K, QuasiIso (a.app (L.obj k)) := by
  constructor
  · intro h k
    exact h (L.obj k)
  · exact familyQuasiIso_of_index_retract_covered L cover a

end HomologicalComplex
