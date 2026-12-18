/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyRootStates
import all DomainsTest.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbRooted
import Mathlib.Tactic.FinCases

/-!
# Tests for the maximum-likelihood and maximum-parsimony root-state estimates

The trees and characters are those of the tests of the rooted Theorem 1, imported with
`import all`.

* On the path with three vertices rooted at its unlabelled middle vertex, with its two leaves in
  different states of a two-state character, both states are maximum-parsimony root states, and
  so both are maximum-likelihood root states.
* On the star with three leaves rooted at one of its leaves, with that leaf in state `false` and
  the two other leaves in state `true`, the only maximum-parsimony root state is `false`, and so
  it is the only maximum-likelihood root state: at a leaf root both estimates are the state of
  that leaf.
-/

public section

namespace DomainsTest.Biology.ComputationalBiology
namespace NoCommonMechanismParsimonyRootStates

open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted
open DomainsTest.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbRooted

-- On the path rooted at its middle vertex, both states are maximum-parsimony root states: each
-- extends the character with one change.
private theorem path_mpRootStates :
    mpRootStates pathTree.G pathTree.label pathTree.root pathCharacter = Set.univ := by
  classical
  ext α
  simp only [Set.mem_univ, iff_true]
  cases α
  · let σ : Fin 3 → Bool := fun v => v = 2
    refine ⟨σ, ?_, ?_, ?_⟩
    · intro x
      fin_cases x <;> decide
    · rw [path_length]
      change changeNumber (SimpleGraph.pathGraph 3) σ = 1
      unfold changeNumber
      rw [@path_edges]
      simp [Finset.filter_insert, Finset.filter_singleton, Changed, σ]
    · decide
  · let σ : Fin 3 → Bool := fun v => v ≠ 0
    refine ⟨σ, ?_, ?_, ?_⟩
    · intro x
      fin_cases x <;> decide
    · rw [path_length]
      change changeNumber (SimpleGraph.pathGraph 3) σ = 1
      unfold changeNumber
      rw [@path_edges]
      simp [Finset.filter_insert, Finset.filter_singleton, Changed, σ]
    · decide

-- So both states are maximum-likelihood root states.
example : mlRootStates pathTree.G pathTree.label pathTree.root pathCharacter = Set.univ := by
  rw [mlRootStates_eq_mpRootStates (by decide) pathTree pathCharacter, path_mpRootStates]

-- On the star rooted at the leaf of the taxon `0`, the only maximum-parsimony root state is the
-- state `false` of that leaf.
private theorem star_mpRootStates :
    mpRootStates starTree.G starTree.label starTree.root starCharacter = {false} := by
  classical
  ext α
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨σ, hσ, -, rfl⟩
    exact hσ 0
  · rintro rfl
    let σ : Fin 4 → Bool := fun v => v ≠ 1
    refine ⟨σ, ?_, ?_, ?_⟩
    · intro x
      fin_cases x <;> decide
    · rw [star_length]
      change changeNumber star σ = 1
      unfold changeNumber
      rw [@star_edges]
      simp [Finset.filter_insert, Finset.filter_singleton, Changed, σ]
    · decide

-- So `false` is the only maximum-likelihood root state.
example : mlRootStates starTree.G starTree.label starTree.root starCharacter = {false} := by
  rw [mlRootStates_eq_mpRootStates (by decide) starTree starCharacter, star_mpRootStates]

end NoCommonMechanismParsimonyRootStates
end DomainsTest.Biology.ComputationalBiology
