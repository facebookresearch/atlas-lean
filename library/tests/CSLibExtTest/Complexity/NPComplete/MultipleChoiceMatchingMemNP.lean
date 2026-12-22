/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipleChoiceMatchingMemNP
import Mathlib.Tactic.FinCases

/-!
# MULTIPLE CHOICE MATCHING NP membership tests

The tests decide a one-edge yes-instance, the same graph with the bound `2` (a well-formed
no-instance), and the yes-instance with its number of vertices written in a second, non-canonical
way, and they extract the verifier that NP membership provides: it accepts a short certificate on
both encodings of the yes-instance and rejects every short certificate on the no-instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultipleChoiceMatchingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MultipleChoiceMatching

-- The edge `0 - 1` of class `0` on the vertices `0` and `1`, with the bound `K`.
private abbrev oneEdge (K : ℕ) : MultipleChoiceMatchingInstance := (2, [(0, 1, 0)], K)

private theorem oneEdge_adj (K : ℕ) : (Graph (oneEdge K)).Adj 0 1 := by
  simp [Graph, oneEdge, edgeList, Cslib.Complexity.Karp.edgeGraph]

-- The only edge of the graph is `{0, 1}`.
private theorem graph_edgeSet_subset (K : ℕ) : (Graph (oneEdge K)).edgeSet ⊆ {s(0, 1)} := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at he
    fin_cases a <;> fin_cases b <;>
      simp_all [Graph, oneEdge, edgeList, Cslib.Complexity.Karp.edgeGraph, Sym2.eq_swap,
        Set.mem_singleton_iff]

-- With the bound `1`, the edge alone is a matching that meets it.
private theorem oneEdge_one :
    WellFormed (oneEdge 1) ∧ MultipleChoiceMatchingFeasible (oneEdge 1) := by
  refine ⟨by unfold WellFormed edgeList oneEdge; decide, _,
    SimpleGraph.Subgraph.IsMatching.subgraphOfAdj (oneEdge_adj 1), ?_, ?_⟩
  · rw [SimpleGraph.edgeSet_subgraphOfAdj, Set.ncard_singleton]
  · intro e he e' he' _ _ _
    simp only [List.mem_singleton] at he he'
    rw [he, he']

-- With the bound `2`, no matching is large enough: the graph has one edge.
private theorem oneEdge_two : ¬ MultipleChoiceMatchingFeasible (oneEdge 2) := by
  rintro ⟨M, -, hcard, -⟩
  have h := Set.ncard_le_ncard (M.edgeSet_subset.trans (graph_edgeSet_subset 2)) (Set.toFinite _)
  rw [Set.ncard_singleton] at h
  have : 2 ≤ M.edgeSet.ncard := hcard
  omega

private theorem yes_accepted : multipleChoiceMatchingDec (bitEncode (oneEdge 1)) = true := by
  simpa [multipleChoiceMatchingDec, bitDecode_bitEncode] using oneEdge_one

private theorem no_rejected : multipleChoiceMatchingDec (bitEncode (oneEdge 2)) = false := by
  simp [multipleChoiceMatchingDec, bitDecode_bitEncode, oneEdge_two]

example : WellFormed (oneEdge 2) := by
  unfold WellFormed edgeList oneEdge
  decide

-- The payload `[false]` is a second encoding of `2` (the decoder supplies the leading one), so
-- this bit string decodes to `oneEdge 1`, although it is not `bitEncode (oneEdge 1)`.
private def yes' : List Bool := delimit [false] ++ bitEncode (oneEdge 1).2

example : yes' ≠ bitEncode (oneEdge 1) := by decide

private theorem yes'_accepted : multipleChoiceMatchingDec yes' = true := by
  have hd : bitDecode (α := MultipleChoiceMatchingInstance) yes' = some (oneEdge 1) := by decide
  simpa [multipleChoiceMatchingDec, hd] using oneEdge_one

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (oneEdge 1)).length ∧
      R (bitEncode (oneEdge 1), w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval yes'.length ∧ R (yes', w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (oneEdge 2)).length →
      R (bitEncode (oneEdge 2), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := multipleChoiceMatching_mem_NP
  refine ⟨p, R, hR, (h _).mp yes_accepted, (h _).mp yes'_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode (oneEdge 2), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [no_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MultipleChoiceMatchingMemNP
