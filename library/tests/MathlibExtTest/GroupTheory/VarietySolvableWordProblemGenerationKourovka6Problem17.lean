/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.VarietySolvableWordProblemGenerationKourovka6Problem17
import Mathlib.Tactic.Push

namespace MathlibExt.GroupTheory

open VarietySolvableWordProblemGenerationKourovka6Problem17Wanted
open NilpotentClassFourVarietyLatticeKourovka3Problem53Wanted (IsFullyInvariant)
open FormationVarietyPGroupsKourovka11Problem21Wanted (SatisfiesLaws)
open WordProblemSolvableShared (WordProblemSolvable)

example : ¬ varietyGeneratedBySolvableWordProblemGroups :=
  varietyGeneratedBySolvableWordProblemGroups_refuted

-- A single nonlaw holds in every member admitting a finite tuple with solvable word problem.
example : ∃ N : Subgroup (FreeGroup ℕ), IsFullyInvariant N ∧ ∃ w : FreeGroup ℕ, w ∉ N ∧
    ∀ (G : Type) [Group G] (n : ℕ) (φ : FreeGroup (Fin n) →* G),
      Function.Surjective φ → WordProblemSolvable φ → SatisfiesLaws (N : Set (FreeGroup ℕ)) G →
      ∀ f : FreeGroup ℕ →* G, f w = 1 := by
  have h := varietyGeneratedBySolvableWordProblemGroups_refuted
  unfold varietyGeneratedBySolvableWordProblemGroups at h
  push Not at h
  exact h

end MathlibExt.GroupTheory
