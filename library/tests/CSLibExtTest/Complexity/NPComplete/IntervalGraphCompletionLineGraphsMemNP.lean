/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphsMemNP

/-!
# Tests for interval graph completion on line graphs
-/

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion
open MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphs

example : intervalGraphCompletionLineGraphsDec ∈ Cslib.Complexity.NP :=
  intervalGraphCompletionLineGraphs_mem_NP

-- The empty bit string does not encode a triple.
example : intervalGraphCompletionLineGraphsDec [] = false := by
  have h : bitDecode (α := IntervalGraphCompletionInstance) [] = none := rfl
  simp [intervalGraphCompletionLineGraphsDec, h]

-- A zero budget is malformed even if the edge list is empty.
example (n : ℕ) : intervalGraphCompletionLineGraphsDec
    (bitEncode ((n, [], 0) : IntervalGraphCompletionInstance)) = false := by
  classical
  simp [intervalGraphCompletionLineGraphsDec, IntervalGraphCompletionLineGraphs.WellFormed,
    IntervalGraphCompletion.WellFormed]

-- The empty graph is both a line graph and an interval graph.
example : intervalGraphCompletionLineGraphsDec
    (bitEncode ((0, [], 1) : IntervalGraphCompletionInstance)) = true := by
  classical
  simp only [intervalGraphCompletionLineGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp [IntervalGraphCompletion.WellFormed], 0, ⊥, ?_⟩, Graph (0, [], 1),
    le_rfl, by simp, (fun _ => 0), (fun _ => 0), fun _ => le_rfl, fun v => Fin.elim0 v⟩
  have : IsEmpty (⊥ : SimpleGraph (Fin 0)).edgeSet := by simp
  exact ⟨⟨Equiv.equivOfIsEmpty _ _, fun {v} => Fin.elim0 v⟩⟩

-- A path with many isolated vertices. The three root edges form a path; the three point
-- intervals all meet, so the missing edge must be charged, in either orientation.
example : verify (bitEncode ((2 ^ 64, [(0, 1), (1, 2)], 1) : IntervalGraphCompletionInstance),
    bitEncode (([(0, 1), (1, 0)], [(2, 0)],
      [(0, (0, 1), (0, 0)), (1, (1, 2), (0, 0)), (2, (2, 3), (0, 0))]) : Cert)) = true := by
  rw [verify_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : check 3 1 [(0, 1), (1, 2)] [(0, 1), (1, 0)] []
    [(0, (0, 1), (0, 0)), (1, (1, 2), (0, 0)), (2, (2, 3), (0, 0))] = false := by
  decide

-- Two vertices cannot name the same root edge, even in reverse order.
example : check 2 1 [(0, 1)] [(0, 1)] []
    [(0, (0, 1), (0, 0)), (1, (1, 0), (0, 0))] = false := by
  decide
