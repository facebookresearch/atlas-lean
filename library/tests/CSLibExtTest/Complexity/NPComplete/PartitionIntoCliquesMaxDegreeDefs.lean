/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesMaxDegreeDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesMaxDegree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open PartitionIntoCliques (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (k : ℕ) (i : PartitionIntoCliquesInstance) :
    partitionIntoCliquesMaxDegreeDec k (bitEncode i) = true ↔
      WellFormed k i ∧ PartitionIntoCliquesFeasible i := by
  simp [partitionIntoCliquesMaxDegreeDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : PartitionIntoCliquesInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- A graph whose distinct vertices are all adjacent is a single clique. -/
private theorem feasible_one (i : PartitionIntoCliquesInstance)
    (h : ∀ u v : Fin i.1, u ≠ v → (Graph i).Adj u v) (hK : 1 ≤ i.2.2) :
    PartitionIntoCliquesFeasible i :=
  ⟨1, hK, fun _ => 0, fun _ x _ y _ hxy => h x y hxy⟩

/-- With at most one clique, two distinct non-adjacent vertices cannot both be covered. -/
private theorem not_feasible_one (i : PartitionIntoCliquesInstance) (hK : i.2.2 ≤ 1)
    (u v : Fin i.1) (huv : u ≠ v) (hn : ¬ (Graph i).Adj u v) :
    ¬ PartitionIntoCliquesFeasible i := by
  rintro ⟨k, hk, c, hc⟩
  have e : c v = c u := Fin.ext (by have := (c u).isLt; have := (c v).isLt; omega)
  exact hn (hc (c u) (show c u = c u from rfl) (show c v = c u from e) huv)

/-- The triangle `0 - 1 - 2 - 0` with bound `K`. -/
private abbrev tri (K : ℕ) : PartitionIntoCliquesInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

/-- Distinct vertices of the triangle are adjacent. -/
private theorem tri_adj (K : ℕ) (u v : Fin 3) (h : u ≠ v) : (Graph (tri K)).Adj u v := by
  rw [graph_adj]
  fin_cases u <;> fin_cases v <;> simp_all

/-- The path `0 - 1 - 2` with bound `K`. -/
private abbrev p3 (K : ℕ) : PartitionIntoCliquesInstance := (3, [(0, 1), (1, 2)], K)

/-- The ends of the path are not adjacent, so one clique does not cover it. -/
private theorem p3_not_feasible : ¬ PartitionIntoCliquesFeasible (p3 1) :=
  not_feasible_one _ le_rfl 0 2 (by decide) (by rw [graph_adj]; decide)

/-- The claw with centre `0` and leaves `1, 2, 3`, with bound `K`. -/
private abbrev claw (K : ℕ) : PartitionIntoCliquesInstance := (4, [(0, 1), (0, 2), (0, 3)], K)

/-- The claw is covered by the cliques `{0, 1}`, `{2}` and `{3}`. -/
private theorem claw_feasible : PartitionIntoCliquesFeasible (claw 3) := by
  refine ⟨3, le_rfl, fun v => if (v : ℕ) = 0 then 0 else ⟨(v : ℕ) - 1,
      by have h : (v : ℕ) < 4 := v.isLt; omega⟩,
    fun j x hx y hy hxy => ?_⟩
  simp only [Set.mem_ofPred_eq] at hx hy
  rw [graph_adj]
  fin_cases x <;> fin_cases y <;> fin_cases j <;> simp_all

/-- The degree of a vertex of an edge-list graph counts the other vertices it is listed with. -/
private theorem degree_edgeGraph (n : ℕ) (es : List (ℕ × ℕ)) (v : Fin n)
    [Fintype ((Cslib.Complexity.Karp.edgeGraph n es).neighborSet v)] :
    (Cslib.Complexity.Karp.edgeGraph n es).degree v = (Finset.univ.filter fun w : Fin n =>
      v ≠ w ∧ (((v : ℕ), (w : ℕ)) ∈ es ∨ ((w : ℕ), (v : ℕ)) ∈ es)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [SimpleGraph.mem_neighborFinset]
  simp [Cslib.Complexity.Karp.edgeGraph]

open Classical in
/-- With `k = 2` the triangle, of degree `2`, is one clique: accepted. -/
example : partitionIntoCliquesMaxDegreeDec 2 (bitEncode (tri 1)) = true := by
  have hw : WellFormed 2 (tri 1) := by
    refine ⟨by unfold PartitionIntoCliques.WellFormed; decide, fun v => ?_⟩
    rw [Graph, degree_edgeGraph]
    revert v
    decide
  simp [partitionIntoCliquesMaxDegreeDec, bitDecode_bitEncode, hw,
    feasible_one (tri 1) (tri_adj 1) le_rfl]

open Classical in
/-- With `k = 2` the path is well formed, but its ends are not adjacent: rejected. -/
example : WellFormed 2 (p3 1) ∧ partitionIntoCliquesMaxDegreeDec 2 (bitEncode (p3 1)) = false := by
  refine ⟨⟨by unfold PartitionIntoCliques.WellFormed; decide, fun v => ?_⟩,
    by simp [partitionIntoCliquesMaxDegreeDec, bitDecode_bitEncode, p3_not_feasible]⟩
  rw [Graph, degree_edgeGraph]
  revert v
  decide

open Classical in
/-- The centre of the claw has degree `3`, so with `k = 2` the claw is malformed, although three
cliques cover it. -/
example : PartitionIntoCliquesFeasible (claw 3) ∧
    partitionIntoCliquesMaxDegreeDec 2 (bitEncode (claw 3)) = false := by
  have h : ¬ WellFormed 2 (claw 3) := by
    rintro ⟨-, hdeg⟩
    have := hdeg 0
    rw [Graph, degree_edgeGraph] at this
    revert this
    decide
  exact ⟨claw_feasible, by simp [partitionIntoCliquesMaxDegreeDec, bitDecode_bitEncode, h]⟩

/-- The bound may not exceed the number of vertices. -/
example : ¬ PartitionIntoCliques.WellFormed (tri 4) := fun h => absurd h.2.2 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example (k : ℕ) : partitionIntoCliquesMaxDegreeDec k [true] = false := by
  have h : bitDecode (α := PartitionIntoCliquesInstance) [true] = none := rfl
  simp [partitionIntoCliquesMaxDegreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesMaxDegree
