/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumMaxFlowSpanningTreeMemNP

/-!
# Boundary cases for MINIMUM MAX-FLOW SPANNING TREE verification

With no edges, one vertex needs no cuts but zero vertices cannot form a tree.
The same verifier must also reject truncated encodings.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumMaxFlowSpanningTreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumMaxFlowSpanningTree
open MetaMathlibExt.Complexity.NPComplete.ShortestTotalPathLengthSpanningTree

private def edgeless (n : ℕ) := bitEncode ((n, [], 1) : ShortestTotalPathLengthSpanningTreeInstance)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    ∀ x ∈ [edgeless 1, edgeless 0, [true]],
      (∃ w, List.length w ≤ p.eval x.length ∧ R (x, w) = true) ↔ x = edgeless 1 := by
  obtain ⟨p, R, hp, spec⟩ := minimumMaxFlowSpanningTree_mem_NP
  refine ⟨p, R, hp, fun x hx => ?_⟩
  rw [← spec x]
  have yes : minimumMaxFlowSpanningTreeDec (edgeless 1) = true := by
    simp only [edgeless, minimumMaxFlowSpanningTreeDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨by unfold WellFormed; decide, ⊥, bot_le, ?_, fun _ _ h => h.elim⟩
    exact ⟨⟨fun u v => by rw [Subsingleton.elim u v]⟩, SimpleGraph.isAcyclic_bot⟩
  refine ⟨fun h => ?_, fun e => e.symm ▸ yes⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · rfl
  · simp only [edgeless, minimumMaxFlowSpanningTreeDec, bitDecode_bitEncode,
      decide_eq_true_eq] at h
    obtain ⟨_, T, _, ht, _⟩ := h
    have hc := ht.ncard_edgeSet_add_one
    simp at hc
  · have hd : bitDecode (α := ShortestTotalPathLengthSpanningTreeInstance) [true] = none := rfl
    simp [minimumMaxFlowSpanningTreeDec, hd] at h

end CSLibExtTest.Complexity.NPComplete.MinimumMaxFlowSpanningTreeMemNP
