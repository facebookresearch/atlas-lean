/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoInducedIsomorphicSubgraphsDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoInducedIsomorphicSubgraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PartitionIntoInducedIsomorphicSubgraphsInstance) :
    partitionIntoInducedIsomorphicSubgraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ PartitionIntoInducedIsomorphicSubgraphsFeasible i := by
  simp [partitionIntoInducedIsomorphicSubgraphsDec, bitDecode_bitEncode]

/-- With a single part, the part is the whole vertex set. -/
private theorem setOf_const {n : ℕ} (k : Fin 1) :
    {v : Fin n | (fun _ => (0 : Fin 1)) v = k} = Set.univ := by
  ext v
  simp [Subsingleton.elim (0 : Fin 1) k]

/-- The single edge, partitioned into one part, which is the pattern itself: accepted. -/
example : partitionIntoInducedIsomorphicSubgraphsDec
    (bitEncode ((2, [(0, 1)], 2, [(0,
        1)]) : PartitionIntoInducedIsomorphicSubgraphsInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 2, [(0,
      1)]) : PartitionIntoInducedIsomorphicSubgraphsInstance) :=
    ⟨by decide, by decide, 1, by decide, rfl⟩
  have hf : PartitionIntoInducedIsomorphicSubgraphsFeasible
      ((2, [(0, 1)], 2, [(0, 1)]) : PartitionIntoInducedIsomorphicSubgraphsInstance) := by
    refine ⟨1, one_pos, fun _ => 0, fun k => ?_⟩
    rw [setOf_const]
    exact ⟨(SimpleGraph.induceUnivIso _).symm⟩
  simp [partitionIntoInducedIsomorphicSubgraphsDec, bitDecode_bitEncode, hw, hf]

/-- A part copying the pattern of two isolated vertices has two vertices, so it is all of the
single edge, which is not edgeless: the well-formed instance is rejected. -/
example : WellFormed ((2, [(0, 1)], 2, []) : PartitionIntoInducedIsomorphicSubgraphsInstance) ∧
    partitionIntoInducedIsomorphicSubgraphsDec
      (bitEncode ((2, [(0, 1)], 2,
          []) : PartitionIntoInducedIsomorphicSubgraphsInstance)) = false := by
  have h : ¬ PartitionIntoInducedIsomorphicSubgraphsFeasible
      ((2, [(0, 1)], 2, []) : PartitionIntoInducedIsomorphicSubgraphsInstance) := by
    rintro ⟨q, -, P, hP⟩
    obtain ⟨φ⟩ := hP (P 0)
    have hc := Fintype.card_congr φ.toEquiv
    have h1 : P 1 = P 0 := by
      by_contra hne
      have hsub : (Finset.univ.filter fun x : Fin 2 => P x = P 0) ⊆ {0} := fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        fin_cases x
        · simp
        · exact absurd hx hne
      have := Finset.card_le_card hsub
      rw [← Fintype.card_subtype] at this
      change Fintype.card (Fin 2) = Fintype.card {v // P v = P 0} at hc
      simp at hc this
      omega
    have hG : ((Graph ((2, [(0, 1)], 2,
        []) : PartitionIntoInducedIsomorphicSubgraphsInstance)).induce
        {v | P v = P 0}).Adj ⟨0, rfl⟩ ⟨1, h1⟩ := by
      simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    have hadj := φ.symm.map_adj_iff.mpr hG
    simp [Pattern, Cslib.Complexity.Karp.edgeGraph] at hadj
  exact ⟨⟨by decide, by decide, 1, by decide, rfl⟩,
    by simp [partitionIntoInducedIsomorphicSubgraphsDec, bitDecode_bitEncode, h]⟩

/-- Copies must be induced: the path `0 - 1 - 2` is a subgraph of the triangle on the same three
vertices, but an induced copy would make the ends of the path adjacent. -/
example : ¬ PartitionIntoInducedIsomorphicSubgraphsFeasible
    ((3, [(0, 1), (1, 2), (0, 2)], 3, [(0, 1), (1,
        2)]) : PartitionIntoInducedIsomorphicSubgraphsInstance) := by
  rintro ⟨q, -, P, hP⟩
  obtain ⟨φ⟩ := hP (P 0)
  have hne : φ 0 ≠ φ 2 := fun e => absurd (φ.injective e) (by decide)
  have hadj : ((Graph ((3, [(0, 1), (1, 2), (0, 2)], 3, [(0, 1), (1,
      2)]) : PartitionIntoInducedIsomorphicSubgraphsInstance)).induce
      {v | P v = P 0}).Adj (φ 0) (φ 2) := by
    have hne' : ((φ 0 : Fin 3)) ≠ (φ 2 : Fin 3) := fun e => hne (Subtype.ext e)
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, Graph,
      Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    revert hne'
    generalize (φ 0 : Fin 3) = a
    generalize (φ 2 : Fin 3) = b
    revert a b
    decide
  have := φ.map_adj_iff.mp hadj
  simp [Pattern, Cslib.Complexity.Karp.edgeGraph] at this

/-- The vertex count must be a multiple of the pattern size. -/
example : ¬ WellFormed ((3, [], 2, []) : PartitionIntoInducedIsomorphicSubgraphsInstance) := by
  rintro ⟨-, -, q, -, hq⟩
  change 3 = q * 2 at hq
  omega

/-- A pattern edge listed in both directions is malformed, although its graph is the single edge,
so the instance is feasible. -/
example : PartitionIntoInducedIsomorphicSubgraphsFeasible
      ((2, [(0, 1)], 2, [(0, 1), (1, 0)]) : PartitionIntoInducedIsomorphicSubgraphsInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], 2, [(0, 1), (1,
        0)]) : PartitionIntoInducedIsomorphicSubgraphsInstance) := by
  refine ⟨⟨1, one_pos, fun _ => 0, fun k => ?_⟩, fun h => absurd h.2.1 (by decide)⟩
  rw [setOf_const]
  have hEq : Pattern ((2, [(0, 1)], 2, [(0, 1), (1,
      0)]) : PartitionIntoInducedIsomorphicSubgraphsInstance) =
      Graph ((2, [(0, 1)], 2, [(0, 1), (1,
          0)]) : PartitionIntoInducedIsomorphicSubgraphsInstance) := by
    ext u v
    simp only [Pattern, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    fin_cases u <;> fin_cases v <;> decide
  rw [hEq]
  exact ⟨(SimpleGraph.induceUnivIso _).symm⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : partitionIntoInducedIsomorphicSubgraphsDec [true] = false := by
  have h : bitDecode (α := PartitionIntoInducedIsomorphicSubgraphsInstance) [true] = none := rfl
  simp [partitionIntoInducedIsomorphicSubgraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoInducedIsomorphicSubgraphs
