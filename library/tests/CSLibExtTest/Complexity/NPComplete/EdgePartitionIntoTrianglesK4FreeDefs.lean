/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesK4FreeDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesK4Free

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open EdgePartitionIntoTriangles (EdgePartitionIntoTrianglesInstance Graph
  EdgePartitionIntoTrianglesFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : EdgePartitionIntoTrianglesInstance) :
    edgePartitionIntoTrianglesK4FreeDec (bitEncode i) = true ↔ WellFormed i ∧
        EdgePartitionIntoTrianglesFeasible i := by
  simp [edgePartitionIntoTrianglesK4FreeDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : EdgePartitionIntoTrianglesInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : EdgePartitionIntoTrianglesInstance := (3, [(0, 1), (1, 2), (0, 2)])

/-- The triangle is covered by the single triangle `{0, 1, 2}`. -/
private theorem triangle_feasible : EdgePartitionIntoTrianglesFeasible triangle := by
  let : DecidableRel (Graph triangle).Adj := fun u v =>
    decidable_of_iff _ (graph_adj triangle u v).symm
  refine ⟨{Finset.univ}, by decide, fun u v _ => ⟨Finset.univ, by simp, fun t ht => ?_⟩⟩
  simpa using ht.1

/-- The path `0 - 1 - 2`. -/
private abbrev path : EdgePartitionIntoTrianglesInstance := (3, [(0, 1), (1, 2)])

/-- A set of triangles covering every edge, no edge by two of them, is an edge partition. -/
private theorem feasible_of_cover (i : EdgePartitionIntoTrianglesInstance) (T : Finset (Finset
    (Fin i.1)))
    (hcl : ∀ t ∈ T, (Graph i).IsNClique 3 t)
    (hex : ∀ u v, (Graph i).Adj u v → ∃ t ∈ T, u ∈ t ∧ v ∈ t)
    (huniq : ∀ u v, (Graph i).Adj u v → ∀ t ∈ T, ∀ t' ∈ T, u ∈ t → v ∈ t → u ∈ t' → v ∈ t' →
      t = t') : EdgePartitionIntoTrianglesFeasible i := by
  refine ⟨T, hcl, fun u v h => ?_⟩
  obtain ⟨t, ht, hu, hv⟩ := hex u v h
  exact ⟨t, ⟨ht, hu, hv⟩, fun t' ⟨ht', hu', hv'⟩ => huniq u v h t' ht' t ht hu' hv' hu hv⟩

set_option synthInstance.maxSize 4096 in
/-- The path has no triangle, so its edge `0 1` lies in no member of any partition. -/
private theorem path_not_feasible : ¬ EdgePartitionIntoTrianglesFeasible path := by
  let : DecidableRel (Graph path).Adj := fun u v => decidable_of_iff _ (graph_adj path u v).symm
  rintro ⟨T, hT, hcov⟩
  obtain ⟨t, ⟨ht, -, -⟩, -⟩ := hcov 0 1 ((graph_adj _ _ _).2 (by decide))
  have none : ∀ t : Finset (Fin 3), ¬ (Graph path).IsNClique 3 t := by decide
  exact none t (hT t ht)

/-- The triangle is `K_4`-free (too few vertices) and partitioned by itself: the decision problem
accepts it. -/
example : edgePartitionIntoTrianglesK4FreeDec (bitEncode triangle) = true := by
  have hw : WellFormed triangle :=
    ⟨by unfold EdgePartitionIntoTriangles.WellFormed; decide,
      SimpleGraph.cliqueFree_of_card_lt (by simp)⟩
  simp [edgePartitionIntoTrianglesK4FreeDec, bitDecode_bitEncode, hw, triangle_feasible]

/-- The path is `K_4`-free but has no triangle: the decision problem rejects it. -/
example : WellFormed path ∧ edgePartitionIntoTrianglesK4FreeDec (bitEncode path) = false :=
  ⟨⟨by unfold EdgePartitionIntoTriangles.WellFormed; decide,
      SimpleGraph.cliqueFree_of_card_lt (by simp)⟩,
    by simp [edgePartitionIntoTrianglesK4FreeDec, bitDecode_bitEncode, path_not_feasible]⟩

/-- `K_4` on `0, 1, 2, 3` with a pendant triangle on each of the edges `0 3`, `1 3`, `2 3`, through
the new vertices `4`, `5`, `6`. -/
private abbrev k4Plus : EdgePartitionIntoTrianglesInstance :=
  (7, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (0, 4), (3, 4), (1, 5), (3, 5), (2, 6),
    (3, 6)])

set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 4096 in
/-- The triangles `0 1 2`, `0 3 4`, `1 3 5` and `2 3 6` cover each of the twelve edges once. -/
private theorem k4Plus_feasible : EdgePartitionIntoTrianglesFeasible k4Plus := by
  let : DecidableRel (Graph k4Plus).Adj := fun u v =>
    decidable_of_iff _ (graph_adj k4Plus u v).symm
  exact feasible_of_cover k4Plus {{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 3, 6}} (by decide)
    (by decide) (by decide)

set_option synthInstance.maxSize 4096 in
/-- `K_4` with three pendant triangles is partitioned into four triangles, but it contains `K_4`:
the decision problem rejects it. -/
example : EdgePartitionIntoTriangles.WellFormed k4Plus ∧
    EdgePartitionIntoTrianglesFeasible k4Plus ∧
        edgePartitionIntoTrianglesK4FreeDec (bitEncode k4Plus) = false := by
  let : DecidableRel (Graph k4Plus).Adj := fun u v =>
    decidable_of_iff _ (graph_adj k4Plus u v).symm
  have hw : ¬ WellFormed k4Plus := fun h => h.2 {0, 1, 2, 3} (by decide)
  exact ⟨by unfold EdgePartitionIntoTriangles.WellFormed; decide, k4Plus_feasible,
    by simp [edgePartitionIntoTrianglesK4FreeDec, bitDecode_bitEncode, hw]⟩

/-- A self-loop is malformed for the underlying instance. -/
example : ¬ WellFormed ((3, [(0, 1), (1, 1)]) : EdgePartitionIntoTrianglesInstance) := fun h =>
  absurd h.1 (by unfold EdgePartitionIntoTriangles.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : edgePartitionIntoTrianglesK4FreeDec [true] = false := by
  have h : bitDecode (α := EdgePartitionIntoTrianglesInstance) [true] = none := rfl
  simp [edgePartitionIntoTrianglesK4FreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesK4Free
