/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.PatternAvoidance
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Pattern-avoiding BST access tests

A four-key permutation avoiding `321`, served from a tree rooted at a different key
from the first request.
-/

namespace CSLibExtTest.ComputerScience.PatternAvoidance

open Cslib.Algorithms.Lean.BinarySearchTree
open Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

private def start : Tree 4 where
  tree := .node 2 (.node 0 .nil (.node 1 .nil .nil)) (.node 3 .nil .nil)
  positive := by decide
  ordered := by simp [Ordered, All]
  full := by
    intro key
    fin_cases key <;> simp

private def requests : List (Fin 4) := [1, 3, 0, 2]

private theorem requests_perm :
    (requests.map fun x => x.val + 1).Perm (List.range' 1 4) := by decide

private theorem requests_avoids :
    ¬ MetaMathlibExt.ContainsPatternSeq (requests.map fun x => x.val + 1) [3, 2, 1] := by decide

example : ∃ C plan finish cost, Serves start requests plan finish cost ∧ cost ≤ C * 4 := by
  have hπ : [3, 2, 1].Perm (List.range' 1 3) := by decide
  obtain ⟨C, hC⟩ := pattern_avoidance_linear_cost [3, 2, 1] hπ
  obtain ⟨plan, finish, cost, hplan, hcost⟩ := hC start requests requests_perm requests_avoids
  exact ⟨C, plan, finish, cost, hplan, hcost⟩

end CSLibExtTest.ComputerScience.PatternAvoidance
