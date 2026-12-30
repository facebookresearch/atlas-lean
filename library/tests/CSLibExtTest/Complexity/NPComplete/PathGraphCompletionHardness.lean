/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PathGraphCompletionHardness
import CSLibExt.Complexity.NPComplete.PathGraphCompletionMemNP
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the SAT reduction to PATH GRAPH COMPLETION -/

namespace CSLibExtTest.Complexity.NPComplete.PathGraphCompletionHardness

open MetaMathlibExt.BitstringEncoding Cslib.Complexity
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.PathGraphCompletion

-- The reduction and membership in NP are about the same decision problem.
example : NPComplete pathGraphCompletionDec :=
  NPComplete.mk pathGraphCompletion_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_pathGraphCompletion)

-- One edge with large labels. The first clique is `0, 1`, and `2, 3, 4, 5` stand for the pairs
-- `(0, 0), (0, 1), (1, 0), (1, 1)`.
example : toPath (100, [(40, 90)], 1) =
    (6, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (1, 5),
      (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)], 1) := by decide

-- No edges: the empty graph.
example : toPath (3, [], 4) = (0, [], 4) := by decide

private theorem decision (i : MinimumLinearArrangement.MinimumLinearArrangementInstance) :
    pathGraphCompletionDec (bitEncode (toPath i)) = true ↔
      MinimumLinearArrangement.WellFormed i ∧
        MinimumLinearArrangement.MinimumLinearArrangementFeasible i := by
  simp only [pathGraphCompletionDec, bitDecode_bitEncode, decide_eq_true_eq, toPath_correct]

-- The two ends of an edge cannot take the same place.
example : pathGraphCompletionDec (bitEncode (toPath (2, [(0, 1)], 1))) = true :=
  (decision _).mpr ⟨by simp [MinimumLinearArrangement.WellFormed], [0, 1], by decide, by decide⟩

example : pathGraphCompletionDec (bitEncode (toPath (2, [(0, 1)], 0))) = false := by
  rw [Bool.eq_false_iff, ne_eq, decision]
  rintro ⟨-, l, hl, hc⟩
  have h0 : 0 ∈ l := hl.mem_iff.mpr (by decide)
  have h : l.idxOf 0 ≠ l.idxOf 1 := fun h => absurd ((List.idxOf_inj h0).mp h) (by decide)
  simp [Nat.dist] at hc
  omega

-- A label out of range, a loop, a repeated edge and an edge listed in both directions.
example : defects (2, [(0, 2)], 5) = [(0, 0)] ∧ defects (2, [(1, 1)], 5) = [(0, 0)] ∧
    defects (2, [(0, 1), (0, 1)], 5) = [(0, 0), (0, 0)] ∧
    defects (2, [(0, 1), (1, 0)], 5) = [(0, 0), (0, 0)] := by decide

example : pathGraphCompletionDec (bitEncode (toPath (2, [(0, 1), (1, 0)], 5))) = false := by
  rw [Bool.eq_false_iff, ne_eq, decision]
  simp [MinimumLinearArrangement.WellFormed]

open Cslib.CookLevin DenseSAT.ToBinary

-- One polynomial-time map handles a satisfiable formula, an unsatisfiable one and a bit string
-- that encodes no formula.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    pathGraphCompletionDec (f (encodeCNF [])) = true ∧
    pathGraphCompletionDec (f (encodeCNF [[]])) = false ∧
    pathGraphCompletionDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_pathGraphCompletion
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.PathGraphCompletionHardness
