/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipleChoiceMatchingBipartiteMemNP

/-!
# Certificates for bipartite MULTIPLE CHOICE MATCHING

Test the same NP verifier on a noncanonical vertex count and a class of three edges.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultipleChoiceMatchingBipartiteMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MultipleChoiceMatchingBipartite
open MetaMathlibExt.Complexity.NPComplete.MultipleChoiceMatching (MultipleChoiceMatchingInstance
  Graph)

-- The payload `[false]` decodes to 2, as does its canonical form `[false, true]`.
private def shortInput : List Bool :=
  delimit [false] ++ bitEncode (([(1, 0, 37)], 1) : List (ℕ × ℕ × ℕ) × ℕ)

private def tooMany : MultipleChoiceMatchingInstance :=
  (4, [(0, 1, 5), (1, 2, 5), (2, 3, 5), (3, 0, 8)], 2)

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V ∧
    (∃ w, w.length ≤ p.eval shortInput.length ∧ V (shortInput, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode tooMany).length →
      V (bitEncode tooMany, w) = false) := by
  obtain ⟨p, V, hv, spec⟩ := multipleChoiceMatchingBipartite_mem_NP
  refine ⟨p, V, hv, (spec _).mp ?_, ?_⟩
  · let i : MultipleChoiceMatchingInstance := (2, [(1, 0, 37)], 1)
    have hd : bitDecode shortInput = some i := by decide
    simp only [multipleChoiceMatchingBipartiteDec, hd, decide_eq_true_eq]
    have h : (Graph i).Adj 1 0 := by
      simp [i, Graph, MetaMathlibExt.Complexity.NPComplete.MultipleChoiceMatching.edgeList,
        Cslib.Complexity.Karp.edgeGraph]
    refine ⟨⟨?_, ?_, fun c => (List.length_filter_le _ _).trans (by decide), rfl⟩,
      (Graph i).subgraphOfAdj h, SimpleGraph.Subgraph.IsMatching.subgraphOfAdj h, ?_, ?_⟩
    · unfold MetaMathlibExt.Complexity.NPComplete.MultipleChoiceMatching.WellFormed
      decide
    · simpa [i, SimpleGraph.IsBipartite] using (Graph i).colorable_of_fintype
    · rw [SimpleGraph.edgeSet_subgraphOfAdj, Set.ncard_singleton]
    · simp [i]
  · intro w hw
    apply Bool.eq_false_iff.mpr
    intro h
    have yes := (spec _).mpr ⟨w, hw, h⟩
    simp only [multipleChoiceMatchingBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq] at yes
    exact absurd (yes.1.2.2.1 5) (by decide)

end CSLibExtTest.Complexity.NPComplete.MultipleChoiceMatchingBipartiteMemNP
