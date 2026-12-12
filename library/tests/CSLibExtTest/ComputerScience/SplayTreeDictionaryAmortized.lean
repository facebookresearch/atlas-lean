/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.SplayTreeDictionaryAmortized

/-!
# Splay-tree dictionary amortized analysis tests

Concrete dictionary operations and a legal run selecting both split outputs.
-/

namespace CSLibExtTest.ComputerScience.SplayTreeDictionaryAmortized

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.SplayTree
open Cslib.Algorithms.Lean.SplayTree.Dictionary

private def tree : BinaryTree ℕ :=
  .node 4 (.node 2 (.node 1 .nil .nil) (.node 3 .nil .nil)) (.node 6 .nil .nil)

private theorem tree_ordered : BinarySearchTree.Ordered tree := by
  simp [tree, BinarySearchTree.Ordered, BinarySearchTree.All]

private theorem tree_size : tree.numNodes = 5 := rfl

example : (step (.access 1) tree).2 = 3 := by decide

example : (step (.access 5) tree).2 = 2 := by decide

example : (step (.insert 2) tree).1 =
    [.node 2 (.node 1 .nil .nil) (.node 4 (.node 3 .nil .nil) (.node 6 .nil .nil))] := by
  decide

example : (step (.insert 5) tree).1 =
    [.node 5 (.node 4 (.node 2 (.node 1 .nil .nil) (.node 3 .nil .nil)) .nil)
      (.node 6 .nil .nil)] := by
  decide

example : (step (.delete 4) tree).1 =
    [.node 3 (.node 2 (.node 1 .nil .nil) .nil) (.node 6 .nil .nil)] := by
  decide

example : (step (.delete 1) tree).1 =
    [.node 2 .nil (.node 4 (.node 3 .nil .nil) (.node 6 .nil .nil))] := by
  decide

example : (step (.delete 5) tree).1 =
    [.node 6 (.node 4 (.node 2 (.node 1 .nil .nil) (.node 3 .nil .nil)) .nil) .nil] := by
  decide

example : (step (.split 3) tree).1 =
    [.node 3 (.node 2 (.node 1 .nil .nil) .nil) .nil,
      .node 4 .nil (.node 6 .nil .nil)] := by
  decide

example : (step (.split 5) tree).1 =
    [.node 4 (.node 2 (.node 1 .nil .nil) (.node 3 .nil .nil)) .nil,
      .node 6 .nil .nil] := by
  decide

example : ∃ C : ℝ, 0 < C ∧
    ∀ op ∈ [Operation.access 1, .access 5, .insert 2, .insert 5,
      .delete 4, .delete 1, .delete 5, .split 3, .split 5],
      ((step op tree).2 : ℝ) + forestPotential (step op tree).1 - potential tree ≤
          C * (Real.logb 2 5 + 1) ∧
        Correct op tree ∧ ∀ s ∈ (step op tree).1, BinarySearchTree.Ordered s := by
  obtain ⟨C, hC, hstep, _⟩ := logarithmic_amortized_cost.{0}
  refine ⟨C, hC, ?_⟩
  intro op _
  exact hstep op tree 5 tree_ordered (by decide) (by rw [tree_size])

private def commands (i : ℕ) : ℕ × Operation ℕ :=
  match i with
  | 0 => (0, .insert 4)
  | 1 => (0, .insert 2)
  | 2 => (0, .insert 6)
  | 3 => (0, .insert 1)
  | 4 => (0, .insert 3)
  | 5 => (0, .split 3)
  | 6 => (1, .insert 5)
  | 7 => (0, .access 1)
  | 8 => (1, .delete 6)
  | _ => (0, .access 7)

private theorem commands_legal :
    ∀ i < 10, (commands i).1 < (run commands i).length := by
  decide

private theorem commands_size :
    ∀ i ≤ 10, forestSize (run commands i) ≤ 6 := by
  decide

example : (run commands 7).length = 2 ∧ forestSize (run commands 7) = 6 := by
  decide

example : (run commands 9)[1]?.getD .nil = .node 5 (.node 4 .nil .nil) .nil := by
  decide

example : ∃ C : ℝ, 0 < C ∧
    (∑ i ∈ Finset.range 10, (runCost commands i : ℝ)) ≤
        C * ((10 : ℝ) * Real.logb 2 6 + 10) ∧
      ∀ i ≤ 10, ∀ t ∈ run commands i, BinarySearchTree.Ordered t := by
  obtain ⟨C, hC, _, hrun⟩ := logarithmic_amortized_cost.{0}
  exact ⟨C, hC, hrun commands 10 6 (by decide) commands_legal commands_size⟩

end CSLibExtTest.ComputerScience.SplayTreeDictionaryAmortized
