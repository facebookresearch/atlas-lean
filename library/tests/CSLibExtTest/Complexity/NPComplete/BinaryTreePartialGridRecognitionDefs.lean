/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BinaryTreePartialGridRecognitionDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.BinaryTreePartialGridRecognition

open MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding
  (UnitLengthTreeGridEmbeddingInstance Graph UnitLengthTreeGridEmbeddingFeasible)
open StatMech.Lattice (Site hypercubicLattice)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : UnitLengthTreeGridEmbeddingInstance) :
    binaryTreePartialGridRecognitionDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitLengthTreeGridEmbeddingFeasible i := by
  simp [binaryTreePartialGridRecognitionDec, bitDecode_bitEncode]

/-- The sum over the two coordinates of a grid point. -/
private theorem sum_two {M : Type} [AddCommMonoid M] (g : Fin 2 → M) :
    ∑ i, g i = g 0 + (g 1 + 0) := rfl

/-- The tree with one edge, `0 — 1`. -/
private abbrev edge : UnitLengthTreeGridEmbeddingInstance := (2, [(0, 1)])

/-- The star with center `0` and the four leaves `1, 2, 3, 4`. -/
private abbrev star4 : UnitLengthTreeGridEmbeddingInstance :=
  (5, [(0, 1), (0, 2), (0, 3), (0, 4)])

/-- The graph of the one-edge tree is the complete graph on two vertices. -/
private theorem edge_graph : Graph edge = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The one-edge tree is well formed: a simple edge list, a tree, and degrees at most `3`. -/
private theorem edge_wellFormed : WellFormed edge := by
  refine ⟨⟨by decide, ?_⟩, fun v => ?_⟩
  · rw [edge_graph]
    exact ⟨SimpleGraph.connected_top, SimpleGraph.IsAcyclic.of_card_le_two (by simp)⟩
  · refine (Set.ncard_le_ncard (Set.subset_univ _)).trans ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide

/-- The grid points `(0, 0)` and `(0, 1)` for the two vertices of the edge. -/
private def edgeSite : Fin 2 → Site 2 := ![![0, 0], ![0, 1]]

/-- The edge lies on a unit grid segment. -/
private theorem edge_feasible : UnitLengthTreeGridEmbeddingFeasible edge := by
  have hinj : Function.Injective edgeSite := by decide
  refine ⟨⟨⟨edgeSite, fun {a b} h => ?_⟩, hinj⟩⟩
  simp only [StatMech.Lattice.hypercubicLattice_adj, sum_two]
  fin_cases a <;> fin_cases b <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph, edgeSite]

/-- The decision problem accepts the encoding of the one-edge tree. -/
example : binaryTreePartialGridRecognitionDec (bitEncode edge) = true := by
  simp [binaryTreePartialGridRecognitionDec, bitDecode_bitEncode, edge_wellFormed,
    edge_feasible]

/-- The grid points of the star: the center at the origin, the leaves at its four
neighbors. -/
private def starSite : Fin 5 → Site 2 := ![![0, 0], ![1, 0], ![-1, 0], ![0, 1], ![0, -1]]

/-- The star with four leaves embeds in the grid, using all four directions at the center. -/
private theorem star4_feasible : UnitLengthTreeGridEmbeddingFeasible star4 := by
  have hinj : Function.Injective starSite := by decide
  refine ⟨⟨⟨starSite, fun {a b} h => ?_⟩, hinj⟩⟩
  simp only [StatMech.Lattice.hypercubicLattice_adj, sum_two]
  fin_cases a <;> fin_cases b <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph, starSite]

/-- Malformed but feasible: the center of the four-leaf star has degree `4`, beyond the
module's bound `3`; the parent's feasibility accepts the star, and the decision problem rejects
it only through the degree clause. -/
example : UnitLengthTreeGridEmbeddingFeasible star4 ∧ ¬ WellFormed star4 ∧
    binaryTreePartialGridRecognitionDec (bitEncode star4) = false := by
  have hw : ¬ WellFormed star4 := by
    intro h
    have hsub :
        (({1, 2, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) ⊆ (Graph star4).neighborSet 0 := by
      intro v hv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl <;>
        simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    have := (Set.ncard_le_ncard hsub).trans (h.2 0)
    rw [Set.ncard_coe_finset] at this
    exact absurd this (by decide)
  exact ⟨star4_feasible, hw, by
    simp [binaryTreePartialGridRecognitionDec, bitDecode_bitEncode, hw]⟩

/-- The star with center `0` and the five leaves `1, …, 5`. -/
private abbrev star5 : UnitLengthTreeGridEmbeddingInstance :=
  (6, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)])

/-- The four unit steps of the grid. -/
private def steps : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

/-- Grid points have four neighbors only, so the five-leaf star does not embed: two leaves
would take the same step from the center. This is the bound the module's degree clause keeps
clear of. -/
example : ¬ UnitLengthTreeGridEmbeddingFeasible star5 := by
  rintro ⟨f⟩
  have hadj : ∀ j : Fin 5, (Graph star5).Adj 0 j.succ := by
    intro j
    fin_cases j <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hstep : ∀ j : Fin 5, (f 0 0 - f j.succ 0, f 0 1 - f j.succ 1) ∈ steps := by
    intro j
    have h : (hypercubicLattice 2).Adj (f 0) (f j.succ) := f.toHom.map_adj (hadj j)
    simp only [StatMech.Lattice.hypercubicLattice_adj, sum_two] at h
    have : (f 0 0 - f j.succ 0 = 1 ∧ f 0 1 - f j.succ 1 = 0) ∨
        (f 0 0 - f j.succ 0 = -1 ∧ f 0 1 - f j.succ 1 = 0) ∨
        (f 0 0 - f j.succ 0 = 0 ∧ f 0 1 - f j.succ 1 = 1) ∨
        (f 0 0 - f j.succ 0 = 0 ∧ f 0 1 - f j.succ 1 = -1) := by omega
    rcases this with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> simp [steps, a, b]
  let g : Fin 5 → steps := fun j => ⟨_, hstep j⟩
  have hg : Function.Injective g := by
    intro a b hab
    simp only [g, Subtype.mk.injEq, Prod.mk.injEq] at hab
    have : f a.succ = f b.succ := by
      funext k
      fin_cases k
      · exact (sub_right_inj.mp hab.1)
      · exact (sub_right_inj.mp hab.2)
    exact Fin.succ_injective _ (f.injective this)
  have := Fintype.card_le_of_injective g hg
  rw [Fintype.card_coe] at this
  exact absurd this (by decide)

/-- Malformed: two vertices without an edge do not form a tree. -/
example : ¬ WellFormed ((2, []) : UnitLengthTreeGridEmbeddingInstance) := by
  intro h
  obtain ⟨p⟩ := h.1.2.1.preconnected 0 1
  cases p with
  | cons hadj _ => simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hadj

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : binaryTreePartialGridRecognitionDec [true] = false := by
  have h : bitDecode (α := UnitLengthTreeGridEmbeddingInstance) [true] = none := rfl
  simp [binaryTreePartialGridRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.BinaryTreePartialGridRecognition
