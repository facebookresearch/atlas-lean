/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.StaticPredecessor

/-! # Tests for inclusive predecessor and rank -/

namespace Cslib.Algorithms.Lean.StaticPredecessor.Tests

open Cslib.Computability.Machines.WordRAM

/-- No predecessor in the empty set, even for a zero-bit word. -/
example : predecessor (w := 0) ∅ 0 = none := by
  rw [predecessor_eq_none_iff]
  simp

/-- The query counts itself, and several occurrences still give just one stored key. -/
example : rank (w := 3) {1, 4, 4, 7} 4 = 2 := by decide

/-- Below the first key the rank and predecessor agree on absence. -/
example : rank (w := 3) {2, 4, 7} 1 = 0 := by
  rw [rank_eq_zero_iff, predecessor_eq_none_iff]
  decide

/-- In a gap the greatest smaller key wins. -/
example : predecessor (w := 3) {1, 4, 7} 6 = some 4 := by
  rw [predecessor_eq_some_iff]
  decide

/-- An exact hit at the largest key is inclusive without incrementing the query. -/
example : predecessor (w := 3) {1, 4, 7} 7 = some 7 := by
  rw [predecessor_eq_some_iff]
  decide

/-- At a stored key the strict x-fast query and the inclusive answer differ. -/
example :
    let t := (XFastTrie.empty (w := 3)).insert 5
    predecessor t.contents 5 = some 5 ∧ t.predecessor 5 = none := by
  intro t
  rw [predecessor_contents, XFastTrie.predecessor_eq_none_iff]
  simp [t, XFastTrie.contents_insert, XFastTrie.empty]

/-- A one-node search tree has strict rank zero and inclusive rank one at its key. -/
example :
    let t : BinaryTree (Fin (2 ^ 2)) := .node 3 .nil .nil
    rank (w := 2) (BinarySearchTree.inorder t).toFinset 3 = BinarySearchTree.rank 3 t + 1 := by
  intro t
  rw [rank_inorder t (by simp [t, BinarySearchTree.Ordered, BinarySearchTree.All])]
  simp [t]

-- This program only serves to test a single query, with a singleton layout.
private def loadKey : Scheme where
  encode _ K := if h : K.Nonempty then [K.max' h] else []
  program := [.literal 0 1, .load 1 0]
  absent _ _ := some 0

/-- Memory starts with query 3 followed by the stored key 2. Two instructions
load the key from cell one and report it in register one. -/
example : loadKey.Realizes (w := 2) {2} 3 2 2 := by
  let input : Fin 2 → BitVec 2 := fun i => if i.val = 0 then 3#2 else 2#2
  refine ⟨2, id, id, rfl, input, ⟨2, Function.update (Function.update (fun _ => 0) 0 1) 1 2,
    input⟩, rfl, ?_, ?_, ?_⟩
  · simp [loadKey, List.ofFn_succ, input]
    decide
  · rw [runsIn_iff]
    refine ⟨fun m => ⟨le_rfl, Nat.lt_two_pow_self.le⟩, ?_⟩
    simp [loadKey, runExact_succ, step_literal, step_load, runExact_zero, input]
  · change some 2 = predecessor (w := 2) {2} 3
    rw [eq_comm, predecessor_eq_some_iff]
    decide

/-- The empty program leaves the absence flag set and cannot report the stored key. -/
example : ¬ ({ loadKey with program := [] } : Scheme).Realizes (w := 2) {2} 3 2 0 := by
  rintro ⟨m, width, space, hw, input, final, _, _, hr, h⟩
  rw [runsIn_iff] at hr
  have he := hr.2
  simp [runExact_zero] at he
  subst final
  have hit : predecessor (w := 2) {2} 3 = some 2 := by
    rw [predecessor_eq_some_iff]
    decide
  simp [Scheme.decode, loadKey, hit] at h

end Cslib.Algorithms.Lean.StaticPredecessor.Tests
