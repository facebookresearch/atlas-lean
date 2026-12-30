/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Rearrangement.PQTreeSearch
import Mathlib.Data.List.Forall2

/-!
# PQ-tree search: orders, gaps, scoring and memory boundaries
-/

namespace Cslib.Bioinformatics.PQTreeSearch.Tests

-- The first and last leaves have the same label but different identities.
private def three (p : Bool) : Tree := .node p (.leaf 0 7) (.leaf 1 8) [.leaf 2 7]

example : (three true).degree = 3 := by decide

example : (three false).nodes.map Tree.record =
    [(0, 0, 7), (0, 1, 8), (0, 2, 7), (2, 3, 0)] := by decide

-- A transposition of the first two children is not a reversal.
example : [(1, 8), (0, 7), (2, 7)] ∈ (three true).frontiers := by
  refine ⟨[[(0, 7)], [(1, 8)], [(2, 7)]], [[(1, 8)], [(0, 7)], [(2, 7)]], ?_, ?_, rfl⟩
  · exact .cons rfl (.cons rfl (.cons rfl .nil))
  · exact List.Perm.swap _ _ _

example : [(1, 8), (0, 7), (2, 7)] ∉ (three false).frontiers := by
  rintro ⟨blocks, order, h, ho, hw⟩
  change List.Forall₂ (fun (s : Set _) v => v ∈ s)
    [{[(0, 7)]}, {[(1, 8)]}, {[(2, 7)]}] blocks at h
  simp [List.forall₂_cons_left_iff] at h
  subst blocks
  change order = _ ∨ order = _ at ho
  rcases ho with rfl | rfl <;> contradiction

-- Reverse, omit one of the two sevens, and skip a genome letter inside the substring.
example : Derives (three false) [5, 9, 4, 6, 3] (compatibility [(9, 7), (6, 8)]) 1 1 1
    [.pair 9 2 7, .skipString 4, .pair 6 1 8, .skipTree 0 7] 0 := by
  refine ⟨?_, by decide, ⟨[3], rfl⟩, rfl, rfl, [0, -0, 0, -0], rfl, by simp⟩
  refine ⟨[[(0, 7)], [(1, 8)], [(2, 7)]], [[(2, 7)], [(1, 8)], [(0, 7)]], ?_, ?_, rfl⟩
  · exact .cons rfl (.cons rfl (.cons rfl .nil))
  · exact Or.inr rfl

-- All leaves deleted at the final gap; the empty substring consumes no letter budget.
example : Derives (.leaf 0 9) [] ⟨fun _ _ => none, fun _ => 3, fun _ => 7⟩ 0 1 0
    [.skipTree 0 9] (-3) := by
  exact ⟨rfl, by decide, ⟨[], rfl⟩, rfl, rfl, [-3], rfl, by simp⟩

-- A one-letter match at nonzero offset, with both deletion budgets and degree bound zero.
example : let I : Input := ⟨.leaf 0 7, by decide, [6, 9, 3], 0, 0⟩
    search (· ≤ 0) (I.encode [(9, 7)]) = true := by
  classical
  intro I
  apply decide_eq_true
  exact ⟨I, [(9, 7)], rfl, by decide +revert, 1, [.pair 9 0 7], 0, 0, le_rfl, 0, le_rfl,
    rfl, by decide +revert, ⟨[3], rfl⟩, rfl, rfl, [0], rfl, by simp⟩

example : Column.weight (compatibility [(2, 7)]) (.pair 7 0 2) = none := rfl

-- An out-of-bounds write is forbidden even if the program would immediately halt.
example : ¬ AccessSafe [.write 0 1, .halt] 2 2 0 (fun _ => 2) := by
  simp [AccessSafe]

end Cslib.Bioinformatics.PQTreeSearch.Tests
