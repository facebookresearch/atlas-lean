/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MatchingWithConflictPairsMemNP

/-!
# MATCHING WITH CONFLICT PAIRS NP membership tests

The tests extract the verifier that NP membership provides and run it on a path with two edges
in conflict, asking for one edge, where some short certificate passes, and on an instance whose
conflict pair repeats an edge, which is malformed, where no short certificate passes.
-/

namespace CSLibExtTest.Complexity.NPComplete.MatchingWithConflictPairsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MatchingWithConflictPairs

-- The path `0 - 1 - 2`, whose two edges are in conflict, asking for one edge.
private abbrev path : MatchingWithConflictPairsInstance :=
  (3, [(0, 1), (1, 2)], [((0, 1), (1, 2))], 1)

-- The matching with the single edge `0 - 1` contains one edge of the conflict pair.
private theorem path_accepted : matchingWithConflictPairsDec (bitEncode path) = true := by
  classical
  simp only [matchingWithConflictPairsDec, bitDecode_bitEncode, decide_eq_true_eq]
  have h : (Graph path).Adj 0 1 := by simp [path, Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨by unfold WellFormed; decide, (Graph path).subgraphOfAdj h,
    SimpleGraph.Subgraph.IsMatching.subgraphOfAdj h, ?_, fun c hc => ?_⟩
  · rw [SimpleGraph.edgeSet_subgraphOfAdj, Set.ncard_singleton]
  · simp only [List.mem_singleton] at hc
    subst hc
    rintro ⟨-, e, he, hmap⟩
    rw [SimpleGraph.edgeSet_subgraphOfAdj, Set.mem_singleton_iff] at he
    subst he
    simp at hmap

-- A conflict pair that repeats the edge `0 - 1` makes the instance malformed.
private abbrev repeated : MatchingWithConflictPairsInstance :=
  (2, [(0, 1)], [((0, 1), (0, 1))], 1)

private theorem repeated_rejected :
    matchingWithConflictPairsDec (bitEncode repeated) = false := by
  have hw : ¬ WellFormed repeated := by unfold WellFormed; decide
  simp [matchingWithConflictPairsDec, bitDecode_bitEncode, hw]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode path).length ∧ R (bitEncode path, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode repeated).length →
      R (bitEncode repeated, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := matchingWithConflictPairs_mem_NP
  refine ⟨p, R, hR, (h _).mp path_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode repeated, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [repeated_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MatchingWithConflictPairsMemNP
