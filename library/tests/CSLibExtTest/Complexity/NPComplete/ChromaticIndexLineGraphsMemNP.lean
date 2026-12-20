/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ChromaticIndexLineGraphsMemNP

/-!
# Tests for CHROMATIC INDEX on line graphs
-/

namespace CSLibExtTest.Complexity.NPComplete.ChromaticIndexLineGraphs

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ChromaticIndexLineGraphs
open MetaMathlibExt.Complexity.NPComplete.EdgeColoring (EdgeColoringInstance)

-- The query preserves the graph and replaces just the budget.
example : completionQuery (bitEncode ((3, [(0, 1)], 2) : EdgeColoringInstance)) =
    bitEncode ((3, [(0, 1)], 20) : EdgeColoringInstance) := by decide

-- Distinguish the two parts of the witness, and reject an overlong part even if the
-- other part is empty and both component verifiers would accept.
example : verify 1 1 (fun z => z.2 == [true]) (fun z => z.2 == [false])
    ([], delimit [true] ++ [false]) = true := by simp [verify]

example : verify 1 1 (fun z => z.2 == [true]) (fun z => z.2 == [false])
    ([], delimit [true] ++ [true]) = false := by simp [verify]

example : verify 1 1 (fun _ => true) (fun _ => true)
    ([], delimit [true, false] ++ []) = false := by simp [verify, -List.append_nil]

example : verify 1 1 (fun _ => true) (fun _ => true)
    ([], delimit [] ++ [true, false]) = false := by simp [verify, -List.append_nil]

-- The empty graph is the line graph of the empty graph, but the color bound must be positive.
example : chromaticIndexLineGraphsDec (bitEncode ((0, [], 1) : EdgeColoringInstance)) = true := by
  simp only [chromaticIndexLineGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by constructor <;> simp, by decide, 0, ⊥, ?_⟩, [], rfl, by simp, by simp⟩
  have : IsEmpty (⊥ : SimpleGraph (Fin 0)).edgeSet := by
    rw [SimpleGraph.edgeSet_bot]
    infer_instance
  exact ⟨⟨Equiv.equivOfIsEmpty _ _, fun {v} => Fin.elim0 v⟩⟩

example : chromaticIndexLineGraphsDec (bitEncode ((0, [], 0) : EdgeColoringInstance)) = false := by
  simp [chromaticIndexLineGraphsDec, bitDecode_bitEncode, WellFormed]

example : chromaticIndexLineGraphsDec [true] = false := by
  have h : bitDecode (α := EdgeColoringInstance) [true] = none := by decide
  simp [chromaticIndexLineGraphsDec, h]

end CSLibExtTest.Complexity.NPComplete.ChromaticIndexLineGraphs
