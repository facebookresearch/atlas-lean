/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutDegreeThreeMemNP

/-!
# NP witnesses for sparse SIMPLE MAX CUT instances

A single edge written with its larger endpoint first admits a cut of size one regardless
of the number of isolated vertices. The same graph with threshold zero must be rejected.
-/

namespace CSLibExtTest.Complexity.NPComplete.SimpleMaxCutDegreeThreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutDegreeThree
open Cslib.Complexity.Karp (edgeGraph)

private def input (n k : ℕ) := bitEncode ((n + 2, [(1, 0)], k) : SimpleMaxCutDegreeThreeInstance)

private theorem one_edge (n : ℕ) : simpleMaxCutDegreeThreeDec (input n 1) = true := by
  classical
  simp only [input, simpleMaxCutDegreeThreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨?_, ?_, Nat.zero_lt_one⟩, {1}, ?_, [(1, 0)], List.Sublist.refl _, le_rfl, ?_⟩
  · simp [MetaMathlibExt.Complexity.NPComplete.MaxCut.WellFormed]
  · intro v
    let N := (edgeGraph (n + 2) [(1, 0)]).neighborFinset v
    have hs : N.map Fin.valEmbedding ⊆ ({0, 1} : Finset ℕ) := by
      intro a ha
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
      have h := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
      simp only [edgeGraph, SimpleGraph.fromRel_adj, List.mem_singleton, Prod.mk.injEq] at h
      rcases h.2 with h | h <;> simp [h.1, h.2]
    change N.card ≤ 3
    rw [← Finset.card_map Fin.valEmbedding]
    exact (Finset.card_le_card hs).trans (by decide)
  · simp
  · simp

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧ ∀ n : ℕ,
      (∃ w : List Bool, w.length ≤ p.eval (input n 1).length ∧ V (input n 1, w) = true) ∧
      ¬∃ w : List Bool, w.length ≤ p.eval (input n 0).length ∧ V (input n 0, w) = true := by
  obtain ⟨p, V, hV, spec⟩ := simpleMaxCutDegreeThree_mem_NP
  refine ⟨p, V, hV, fun n => ⟨(spec _).mp (one_edge n), fun h => ?_⟩⟩
  have bad := (spec _).mpr h
  simp [input, simpleMaxCutDegreeThreeDec, WellFormed] at bad

end CSLibExtTest.Complexity.NPComplete.SimpleMaxCutDegreeThreeMemNP
