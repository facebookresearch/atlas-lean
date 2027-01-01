/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DominatingSetUndirectedPathGraphsDefs

/-! Tests for DOMINATING SET on undirected path graphs. -/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetUndirectedPathGraphs

open BitstringEncoding DominatingSet

-- A singleton path represents the only vertex, which dominates itself.
example : dominatingSetUndirectedPathGraphsDec
    (bitEncode ((1, [], 1) : DominatingSetInstance)) = true := by
  have h : IsUndirectedPathGraph (Graph (1, [], 1)) := by
    refine ⟨1, SimpleGraph.pathGraph 1, SimpleGraph.isTree_pathGraph_add_one 0,
      fun _ => {0}, fun _ => ⟨0, 0, .nil, .nil, by simp⟩, fun u v h => ?_⟩
    exact (h (Subsingleton.elim u v)).elim
  simp only [dominatingSetUndirectedPathGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨⟨by simp [DominatingSet.WellFormed], h, by decide, by decide⟩,
    Finset.univ, by simp, fun _ => Or.inl (Finset.mem_univ _)⟩

example : dominatingSetUndirectedPathGraphsDec [true] = false := by
  have h : bitDecode (α := DominatingSetInstance) [true] = none := rfl
  simp [dominatingSetUndirectedPathGraphsDec, h]

example : dominatingSetUndirectedPathGraphsDec
    (bitEncode ((2, [(0, 1)], 3) : DominatingSetInstance)) = false := by
  simp [dominatingSetUndirectedPathGraphsDec, WellFormed]

example : ¬ WellFormed (1, [], 0) := fun h => (Nat.lt_irrefl 0) h.2.2.1

end MetaMathlibExt.Complexity.NPComplete.DominatingSetUndirectedPathGraphs
