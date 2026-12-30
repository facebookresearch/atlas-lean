/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsHardness
import CSLibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsMemNP
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction from SAT to PARTITION INTO HAMILTONIAN SUBGRAPHS -/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsHardness

open Cslib.CookLevin MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open Cslib.Complexity.Karp (ColProper)
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphs

-- With membership in NP, the reduction gives NP-completeness.
example : Cslib.Complexity.NPComplete partitionIntoHamiltonianSubgraphsDec :=
  ⟨partitionIntoHamiltonianSubgraphs_mem_NP,
    .of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_partitionIntoHamiltonianSubgraphs⟩

-- One map accepts the empty formula, and rejects a contradiction, an empty clause and every bit
-- string that encodes no formula.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    partitionIntoHamiltonianSubgraphsDec (f (encodeCNF [])) = true ∧
    partitionIntoHamiltonianSubgraphsDec (f (encodeCNF [[(5, true)], [(5, false)]])) = false ∧
    partitionIntoHamiltonianSubgraphsDec (f (encodeCNF [[]])) = false ∧
    ∀ x, decodeCNF x = none → partitionIntoHamiltonianSubgraphsDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_partitionIntoHamiltonianSubgraphs
  refine ⟨f, hf, ?_⟩
  simp only [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
  exact ⟨by simp [CNFSat], by simp [CNFSat], by simp [CNFSat],
    fun x hx => by simp [satDec_of_decodeCNF_eq_none hx]⟩

-- One edge gives four layers of six cells and two hubs. Its layer is the last one, where two cells
-- of the same color have opposite arcs.
example : (digraph 2 [(0, 1)]).1 = 26 ∧ (digraph 2 [(0, 1)]).2.length = 54 := by decide
example : cell 2 3 (0, 1) = 19 ∧ cell 2 3 (1, 1) = 22 ∧
    (19, 22) ∈ (digraph 2 [(0, 1)]).2 ∧ (22, 19) ∈ (digraph 2 [(0, 1)]).2 := by decide

private def triangle : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2)]

-- The triangle has a proper 3-coloring, so its digraph is accepted.
example : partitionIntoHamiltonianSubgraphsDec (bitEncode (digraph 3 triangle)) = true := by
  simp only [partitionIntoHamiltonianSubgraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨wellFormed_digraph (by decide), (feasible_digraph (by decide)).2
    ⟨fun x => Fin.ofNat 3 x, by unfold ColProper; decide⟩⟩

-- The complete graph on four vertices has none. Its digraph is well-formed, but rejected.
example : WellFormed (digraph 4 (triangle ++ [(0, 3), (1, 3), (2, 3)])) ∧
    partitionIntoHamiltonianSubgraphsDec
      (bitEncode (digraph 4 (triangle ++ [(0, 3), (1, 3), (2, 3)]))) = false := by
  have hw := wellFormed_digraph (n := 4) (es := triangle ++ [(0, 3), (1, 3), (2, 3)]) (by decide)
  refine ⟨hw, ?_⟩
  simp only [partitionIntoHamiltonianSubgraphsDec, bitDecode_bitEncode, hw, true_and,
    decide_eq_false_iff_not]
  rw [feasible_digraph (by decide)]
  rintro ⟨c, hc⟩
  simp only [ColProper, triangle, List.cons_append, List.nil_append, List.forall_mem_cons] at hc
  omega

end CSLibExtTest.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsHardness
