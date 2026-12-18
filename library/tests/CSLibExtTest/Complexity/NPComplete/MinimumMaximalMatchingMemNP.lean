/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumMaximalMatchingMemNP

/-!
# MINIMUM MAXIMAL MATCHING NP membership tests

The tests decide the graph with the one edge `0 - 1` on two vertices, with the bound `1` (a
yes-instance) and with the bound `0` (a malformed instance), and they extract the verifier that NP
membership provides: it accepts a short certificate for the first instance and rejects every short
certificate for the second.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumMaximalMatchingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatching

/-- The one edge `0 - 1` on two vertices; bound `K`. -/
private abbrev oneEdge (K : ℕ) : MinimumMaximalMatchingInstance := (2, [(0, 1)], K)

private theorem oneEdge_adj (K : ℕ) : (Graph (oneEdge K)).Adj (0 : Fin 2) 1 := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- With the bound `1`, the edge itself is a maximal matching. -/
private theorem oneEdge_accepted : minimumMaximalMatchingDec (bitEncode (oneEdge 1)) = true := by
  classical
  simp only [minimumMaximalMatchingDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, (Graph (oneEdge 1)).subgraphOfAdj (oneEdge_adj 1),
    SimpleGraph.Subgraph.IsMatching.subgraphOfAdj (oneEdge_adj 1), ?_, fun u v huv hn => ?_⟩
  · rw [SimpleGraph.edgeSet_subgraphOfAdj, Set.ncard_singleton]
  · refine absurd ?_ hn
    rw [SimpleGraph.subgraphOfAdj_adj]
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at huv
    obtain ⟨u, hu⟩ := u
    obtain ⟨v, hv⟩ := v
    simp only [ne_eq, Fin.mk.injEq, List.mem_singleton, Prod.mk.injEq] at huv
    rcases huv.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap

/-- With the bound `0`, the instance is malformed. -/
private theorem oneEdge_zero_rejected :
    minimumMaximalMatchingDec (bitEncode (oneEdge 0)) = false := by
  have hw : ¬ WellFormed (oneEdge 0) := by unfold WellFormed; decide
  simp [minimumMaximalMatchingDec, bitDecode_bitEncode, hw]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (oneEdge 1)).length ∧
      R (bitEncode (oneEdge 1), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (oneEdge 0)).length →
      R (bitEncode (oneEdge 0), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := minimumMaximalMatching_mem_NP
  refine ⟨p, R, hR, (h _).mp oneEdge_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode (oneEdge 0), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [oneEdge_zero_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MinimumMaximalMatchingMemNP
