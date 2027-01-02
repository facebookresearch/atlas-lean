/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Search.EggDrop
import Mathlib.Tactic

/-! # Tests for the egg-drop puzzle

* Two eggs and $14$ drops suffice for $100$ floors, and two eggs and $13$ drops do not.
* Three eggs and $9$ drops suffice for $100$ floors, and three eggs and $8$ drops do not.
* With no egg, only a building of no floor can be searched.

Every hypothesis of the theorem is proved for these examples. -/

namespace CSLibExtTest.Algorithms.Lean.EggDrop

open Cslib.Algorithms.Lean.EggDrop Finset

/-- Two eggs and $14$ drops suffice for $100$ floors, and two eggs and $13$ drops do not. -/
example : (∃ s : DecisionTree, s.Valid 2 14 ∧ ∀ θ ∈ Icc 1 101, s.result θ = θ) ∧
    ¬ ∃ s : DecisionTree, s.Valid 2 13 ∧ ∀ θ ∈ Icc 1 101, s.result θ = θ := by
  refine ⟨(exists_decisionTree_iff 2 14 100).2 (by decide), fun h => ?_⟩
  have := (exists_decisionTree_iff 2 13 100).1 h
  revert this
  decide

/-- Three eggs and $9$ drops suffice for $100$ floors, and three eggs and $8$ drops do not. -/
example : (∃ s : DecisionTree, s.Valid 3 9 ∧ ∀ θ ∈ Icc 1 101, s.result θ = θ) ∧
    ¬ ∃ s : DecisionTree, s.Valid 3 8 ∧ ∀ θ ∈ Icc 1 101, s.result θ = θ := by
  refine ⟨(exists_decisionTree_iff 3 9 100).2 (by decide), fun h => ?_⟩
  have := (exists_decisionTree_iff 3 8 100).1 h
  revert this
  decide

/-- With no egg, only a building of no floor can be searched. -/
example (d n : ℕ) :
    (∃ s : DecisionTree, s.Valid 0 d ∧ ∀ θ ∈ Icc 1 (n + 1), s.result θ = θ) ↔ n = 0 := by
  rw [exists_decisionTree_iff]
  simp

end CSLibExtTest.Algorithms.Lean.EggDrop
