/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SubgraphIsomorphismCliqueDecPolyManyOneRedSubgraphIsomorphism

/-!
# Tests for the CLIQUE to SUBGRAPH ISOMORPHISM reduction

Acceptance, infeasibility, malformed instances, and undecodable inputs are checked separately.
-/

namespace CSLibExtTest.Complexity.NPComplete.SubgraphIsomorphism

open MetaMathlibExt.Complexity.NPComplete.SubgraphIsomorphism
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp

private theorem reduction_has_polynomial_witness :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      ∀ x, cliqueDec x = subgraphIsomorphismDec (f x) :=
  cliqueDec_polyManyOneRed_subgraphIsomorphism

private theorem reduction_preserves_acceptance_and_rejection :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      (∀ x, cliqueDec x = true ↔ subgraphIsomorphismDec (f x) = true) ∧
      (∀ x, cliqueDec x = false ↔ subgraphIsomorphismDec (f x) = false) := by
  obtain ⟨f, hp, h⟩ := reduction_has_polynomial_witness
  exact ⟨f, hp, fun x => by rw [h x], fun x => by rw [h x]⟩

private theorem reduction_accepts_a_two_vertex_clique :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      subgraphIsomorphismDec (f (encodeKG 2 3 [true, false, false])) = true := by
  classical
  obtain ⟨f, hp, h⟩ := reduction_has_polynomial_witness
  refine ⟨f, hp, ?_⟩
  rw [← h]
  simp only [cliqueDec, kgDec, decide_eq_true_eq]
  refine ⟨2, 3, [true, false, false], rfl, by decide, ?_⟩
  refine ⟨{0, 2}, ?_⟩
  rw [SimpleGraph.isNClique_iff]
  refine ⟨?_, by decide⟩
  intro a ha b hb hab
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact False.elim (hab rfl)
  · constructor <;> decide
  · constructor <;> decide
  · exact False.elim (hab rfl)

private theorem edge_pattern_in_triangle :
    subgraphIsomorphismDec (bitEncode
      ((3, [(0, 1), (0, 2), (1, 2)], 2, [(0, 1)]) : SubgraphIsomorphismInstance)) = true := by
  classical
  rw [subgraphIsomorphismDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], ?_⟩
  refine ⟨fun v => ⟨v.val, Nat.lt_of_lt_of_le v.isLt (by decide)⟩, ?_, ?_⟩
  · intro a b h
    have hv := congrArg Fin.val h
    exact Fin.ext hv
  · intro e he h1 h2
    simp only [List.mem_singleton] at he
    subst e
    simp [GraphHost, edgeGraph, SimpleGraph.fromRel]

private theorem too_many_pattern_vertices :
    subgraphIsomorphismDec (bitEncode
      ((2, [(0, 1)], 3, [(0, 1), (0, 2), (1, 2)]) : SubgraphIsomorphismInstance)) = false := by
  classical
  rw [subgraphIsomorphismDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, f, hf, _⟩
  have h := Fintype.card_le_of_injective f hf
  simp at h

private theorem repeated_host_edge_rejected :
    subgraphIsomorphismDec (bitEncode
      ((3, [(0, 1), (0, 1)], 2, [(0, 1)]) : SubgraphIsomorphismInstance)) = false := by
  classical
  simp [subgraphIsomorphismDec, WellFormed]

private theorem reversed_pattern_edge_rejected :
    subgraphIsomorphismDec (bitEncode
      ((3, [(0, 1), (0, 2), (1, 2)], 2, [(0, 1), (1, 0)]) :
        SubgraphIsomorphismInstance)) = false := by
  classical
  simp [subgraphIsomorphismDec, WellFormed]

private theorem undecodable_input_rejected : subgraphIsomorphismDec [] = false := by
  rfl

end CSLibExtTest.Complexity.NPComplete.SubgraphIsomorphism
