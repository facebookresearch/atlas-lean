/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.Karp.FixedSizeIndependentSet
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect

/-! Tests for `Cslib.Complexity.Karp.indSetDecOfSize`. -/

namespace CSLibExtTest.FixedSizeIndependentSet

open Cslib.Complexity.Karp

/-- The graph with one vertex has an independent set of one vertex. -/
example : indSetDecOfSize 1 (encodeKG 1 1 []) = true := by
  rw [indSetDecOfSize_eq, kgDec_encodeKG_eq_true]
  refine ⟨rfl, rfl, {0}, ?_⟩
  exact ⟨by simp [SimpleGraph.IsIndepSet], rfl⟩

/-- The graph with one vertex has no independent set of two vertices. -/
example : indSetDecOfSize 2 (encodeKG 2 1 []) = false :=
  indSetDecOfSize_encodeKG_of_lt [] (by decide)

/-- An instance whose target size is not $t$ is rejected. -/
example (t k n : ℕ) (bits : List Bool) (h : k ≠ t) :
    indSetDecOfSize t (encodeKG k n bits) = false := by
  rw [Bool.eq_false_iff, ne_eq, indSetDecOfSize_eq, kgDec_encodeKG_eq_true]
  rintro ⟨-, hk, -⟩
  exact h hk

/-- INDEPENDENT-SET with target size $2$ rejects the instance of the graph with two adjacent
vertices and target size $2$. -/
example : indSetDecOfSize 2 (encodeKG 2 2 [true]) = false := by
  rw [Bool.eq_false_iff, ne_eq, indSetDecOfSize_eq, kgDec_encodeKG_eq_true]
  rintro ⟨-, -, s, hs⟩
  have hs' : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hs.card_eq)
  subst hs'
  have hadj : (toGraph 2 [true]).Adj 0 1 := ⟨by decide, by decide⟩
  exact hs.isIndepSet (Finset.mem_coe.2 (Finset.mem_univ 0)) (Finset.mem_coe.2 (Finset.mem_univ 1))
    (by decide) hadj

/-- INDEPENDENT-SET with target size $2$ accepts the instance of the graph with two nonadjacent
vertices and target size $2$. -/
example : indSetDecOfSize 2 (encodeKG 2 2 [false]) = true := by
  rw [indSetDecOfSize_eq, kgDec_encodeKG_eq_true]
  refine ⟨by decide, rfl, Finset.univ, ⟨?_, by simp⟩⟩
  intro i _ j _ hij h
  have : ∀ i j : Fin 2, ¬ (i ≠ j ∧ adjBits 2 [false] i j = true) := by decide
  exact this i j h

end CSLibExtTest.FixedSizeIndependentSet
