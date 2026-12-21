/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesK4FreeDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesK4Free

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliques

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PartitionIntoCliquesInstance) :
    partitionIntoCliquesK4FreeDec (bitEncode i) = true ↔
      WellFormed i ∧ PartitionIntoCliquesFeasible i := by
  simp [partitionIntoCliquesK4FreeDec, bitDecode_bitEncode]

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

/-- The triangle has too few vertices for a 4-clique and is one clique: accepted. -/
example : partitionIntoCliquesK4FreeDec (bitEncode (tri 1)) = true := by
  have hw : WellFormed (tri 1) := ⟨by unfold PartitionIntoCliques.WellFormed; decide,
    SimpleGraph.cliqueFree_of_card_lt (by simp)⟩
  simp [partitionIntoCliquesK4FreeDec, bitDecode_bitEncode, hw,
    feasible_one (tri 1) (tri_adj 1) le_rfl]

/-- The path is `K₄`-free, but its ends are not adjacent: the well-formed bound `1` is
rejected. -/
example : WellFormed (p3 1) ∧ partitionIntoCliquesK4FreeDec (bitEncode (p3 1)) = false :=
  ⟨⟨by unfold PartitionIntoCliques.WellFormed; decide, SimpleGraph.cliqueFree_of_card_lt (by simp)⟩,
    by simp [partitionIntoCliquesK4FreeDec, bitDecode_bitEncode, p3_not_feasible]⟩

/-- The complete graph on four vertices with bound `K`. -/
private abbrev k4 (K : ℕ) : PartitionIntoCliquesInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], K)

/-- `K₄` is one clique, but it is a 4-clique: the decision problem rejects it. -/
example : PartitionIntoCliquesFeasible (k4 1) ∧
    partitionIntoCliquesK4FreeDec (bitEncode (k4 1)) = false := by
  have hadj : ∀ u v : Fin 4, u ≠ v → (Graph (k4 1)).Adj u v := fun u v huv => by
    rw [graph_adj]
    fin_cases u <;> fin_cases v <;> simp_all
  have h : ¬ WellFormed (k4 1) := fun h =>
    h.2 Finset.univ ⟨fun x _ y _ hxy => hadj x y hxy, by simp⟩
  exact ⟨feasible_one _ hadj le_rfl,
    by simp [partitionIntoCliquesK4FreeDec, bitDecode_bitEncode, h]⟩

/-- The bound may not exceed the number of vertices. -/
example : ¬ PartitionIntoCliques.WellFormed (tri 4) := fun h => absurd h.2.2 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : partitionIntoCliquesK4FreeDec [true] = false := by
  have h : bitDecode (α := PartitionIntoCliquesInstance) [true] = none := rfl
  simp [partitionIntoCliquesK4FreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesK4Free
