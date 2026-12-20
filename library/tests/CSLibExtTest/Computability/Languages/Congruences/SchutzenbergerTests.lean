/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.Congruences.Schutzenberger

/-! # Tests for the converse of Schützenberger's theorem -/

open scoped Computability

namespace Cslib.Language.SchutzenbergerConverseWanted

example {α : Type} [Finite α] (L : Language α) :
    IsStarFree L ↔ L.IsRegular ∧ IsAperiodic (SyntacticMonoid L) :=
  ⟨fun h => ⟨h.isRegular, h.aperiodic_syntacticMonoid⟩,
    fun h => schutzenberger_converse h.1 h.2⟩

-- The converse also applies when there are no letters at all.
example (L : Language Empty) (h : L.IsRegular) : IsStarFree L := by
  apply schutzenberger_converse h
  intro x
  obtain ⟨w, rfl⟩ := syntacticMorphism_surjective L x
  have hw : w = 1 := Subsingleton.elim _ _
  exact ⟨0, by simp [hw]⟩

#print axioms schutzenberger_converse

end Cslib.Language.SchutzenbergerConverseWanted
