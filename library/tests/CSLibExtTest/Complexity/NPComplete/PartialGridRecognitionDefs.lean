/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartialGridRecognitionDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PartialGridRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open UnitLengthTreeGridEmbedding (UnitLengthTreeGridEmbeddingInstance Graph
  UnitLengthTreeGridEmbeddingFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : UnitLengthTreeGridEmbeddingInstance) :
    partialGridRecognitionDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitLengthTreeGridEmbeddingFeasible i := by
  simp [partialGridRecognitionDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : UnitLengthTreeGridEmbeddingInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The 4-cycle `0 - 1 - 2 - 3 - 0`. -/
private abbrev c4 : UnitLengthTreeGridEmbeddingInstance := (4, [(0, 1), (1, 2), (2, 3), (0, 3)])

/-- The 4-cycle is the unit square `(0, 0), (1, 0), (1, 1), (0, 1)` of the grid. -/
private theorem c4_feasible : UnitLengthTreeGridEmbeddingFeasible c4 := by
  let f : Fin 4 → StatMech.Lattice.Site 2 := ![![0, 0], ![1, 0], ![1, 1], ![0, 1]]
  have hadj : ∀ a b : Fin 4, (a ≠ b ∧ (((a : ℕ), (b : ℕ)) ∈ c4.2 ∨ ((b : ℕ), (a : ℕ)) ∈ c4.2)) →
      (f a 0 - f b 0).natAbs + (f a 1 - f b 1).natAbs = 1 := by
    decide
  have hinj : ∀ a b : Fin 4, f a 0 = f b 0 → f a 1 = f b 1 → a = b := by
    decide
  refine ⟨⟨⟨f, fun {a b} h => ?_⟩, fun a b h => ?_⟩⟩
  · rw [graph_adj] at h
    rw [StatMech.Lattice.hypercubicLattice_adj, Fin.sum_univ_two]
    exact hadj a b h
  · exact hinj a b (congrFun h 0) (congrFun h 1)

/-- Adjacent sites of the lattice have coordinate sums of different parity. -/
private theorem parity_of_adj (x y : StatMech.Lattice.Site 2)
    (h : (StatMech.Lattice.hypercubicLattice 2).Adj x y) :
    (x 0 + x 1) % 2 ≠ (y 0 + y 1) % 2 := by
  rw [StatMech.Lattice.hypercubicLattice_adj, Fin.sum_univ_two] at h
  omega

/-- The triangle `0 - 1 - 2 - 0`. -/
private abbrev tri : UnitLengthTreeGridEmbeddingInstance := (3, [(0, 1), (1, 2), (0, 2)])

/-- The lattice is bipartite, so its pairwise adjacent sites would need three parities: the
triangle is not a subgraph. -/
private theorem tri_not_feasible : ¬ UnitLengthTreeGridEmbeddingFeasible tri := by
  rintro ⟨f⟩
  have e : ∀ a b : Fin 3, a ≠ b → (Graph tri).Adj a b := fun a b h => by
    rw [graph_adj]
    fin_cases a <;> fin_cases b <;> simp_all
  have a01 := parity_of_adj _ _ (f.toHom.map_adj (e 0 1 (by decide)))
  have a12 := parity_of_adj _ _ (f.toHom.map_adj (e 1 2 (by decide)))
  have a02 := parity_of_adj _ _ (f.toHom.map_adj (e 0 2 (by decide)))
  omega

/-- The 4-cycle is not a tree, so the tree version of the problem rejects it as malformed; here it
is well formed, and it is the unit square of the grid: accepted. -/
example : ¬ UnitLengthTreeGridEmbedding.WellFormed c4 ∧
    partialGridRecognitionDec (bitEncode c4) = true := by
  have hw : WellFormed c4 := by unfold WellFormed; decide
  refine ⟨fun h => ?_, by simp [partialGridRecognitionDec, bitDecode_bitEncode, hw, c4_feasible]⟩
  have a : ∀ u v : Fin 4, (u, v) ∈ [((0 : Fin 4), (1 : Fin 4)), (0, 3), (3, 2), (2, 1)] →
      (Graph c4).Adj u v := fun u v huv => by
    rw [graph_adj]
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have e := (h.2.isAcyclic.subsingleton_path 0 1).elim
    ⟨SimpleGraph.Walk.cons (a 0 1 (by simp)) .nil, by simp⟩
    ⟨SimpleGraph.Walk.cons (a 0 3 (by simp)) (SimpleGraph.Walk.cons (a 3 2 (by simp))
      (SimpleGraph.Walk.cons (a 2 1 (by simp)) .nil)), by rw [SimpleGraph.Walk.isPath_def]; simp⟩
  have := congrArg (fun p : (Graph c4).Path 0 1 => p.1.length) e
  simp at this

/-- The triangle is a well-formed graph but not a subgraph of the grid: rejected. -/
example : WellFormed tri ∧ partialGridRecognitionDec (bitEncode tri) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [partialGridRecognitionDec, bitDecode_bitEncode, tri_not_feasible]⟩

/-- An edge listed in both directions is malformed. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)]) : UnitLengthTreeGridEmbeddingInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : partialGridRecognitionDec [true] = false := by
  have h : bitDecode (α := UnitLengthTreeGridEmbeddingInstance) [true] = none := rfl
  simp [partialGridRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartialGridRecognition
