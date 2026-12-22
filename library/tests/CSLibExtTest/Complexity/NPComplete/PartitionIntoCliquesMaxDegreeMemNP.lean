/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesMaxDegreeMemNP

/-!
# Tests for bounded-degree PARTITION INTO CLIQUES in NP

One polynomial-time verifier handles arbitrarily many isolated vertices. It must also reject an
edge listed in both orientations and a graph with four edges at one vertex for degree bound three.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesMaxDegree

open MetaMathlibExt.BitstringEncoding
open PartitionIntoCliques (PartitionIntoCliquesInstance Graph)

example (k : ℕ) (hk : 3 ≤ k) : partitionIntoCliquesMaxDegreeDec k ∈ Cslib.Complexity.NP :=
  partitionIntoCliquesMaxDegree_mem_NP k hk

private abbrev isolated (n : ℕ) : PartitionIntoCliquesInstance := (n, [], n)

private abbrev reversedEdge : PartitionIntoCliquesInstance := (2, [(1, 0), (0, 1)], 2)

private abbrev fourStar : PartitionIntoCliquesInstance :=
  (5, [(0, 1), (2, 0), (0, 3), (4, 0)], 5)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∀ n > 0, ∃ w : List Bool, w.length ≤ p.eval (bitEncode (isolated n)).length ∧
      R (bitEncode (isolated n), w) = true) ∧
    (∀ i ∈ [reversedEdge, fourStar], ∀ w : List Bool, w.length ≤ p.eval (bitEncode i).length →
      R (bitEncode i, w) = false) := by
  classical
  obtain ⟨p, R, hp, h⟩ := partitionIntoCliquesMaxDegree_mem_NP 3 le_rfl
  refine ⟨p, R, hp, fun n hn => (h _).mp ?_, ?_⟩
  · simp only [partitionIntoCliquesMaxDegreeDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨⟨by simp [PartitionIntoCliques.WellFormed, hn], fun v => ?_⟩,
      n, le_rfl, id, fun j u hu v hv hne => (hne (Eq.trans hu (Eq.symm hv))).elim⟩
    have hempty : (Graph (isolated n)).neighborFinset v = ∅ := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, Graph, Cslib.Complexity.Karp.edgeGraph,
        SimpleGraph.fromRel_adj]
      simp [isolated]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hempty, Finset.card_empty]
    decide
  · intro i hi w hw
    by_contra! hpass
    have ha := (h _).mpr ⟨w, hw, by simpa using hpass⟩
    simp only [partitionIntoCliquesMaxDegreeDec, bitDecode_bitEncode, decide_eq_true_eq] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ha.1.1.1.2 (1, 0) (by decide) |>.2.2.2 <| by decide
    · have hdeg := ha.1.2 0
      have sub : ({1, 2, 3, 4} : Finset (Fin 5)) ⊆ (Graph fourStar).neighborFinset 0 := by
        intro v hv
        rw [SimpleGraph.mem_neighborFinset, Graph, Cslib.Complexity.Karp.edgeGraph,
          SimpleGraph.fromRel_adj]
        revert v
        decide
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
      exact absurd ((Finset.card_le_card sub).trans hdeg) (by decide)

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesMaxDegree
