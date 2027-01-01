/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Approximation.WeightedTreeAugmentation
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Tests for the weighted tree augmentation problem

* `parallelLinks`: the path on the two vertices `0` and `1` with one link `{0, 1}` parallel to its
  only edge; `parallelTree` adds that it is a tree and `parallel` gives the link weight `1`. The
  link alone is feasible and optimal, so the multigraph of the edge and the link, kept as two
  parallel edges, is 2-edge-connected; the empty set is not feasible. The all-ones vector is
  feasible for the cut LP and the zero vector is not.
* `path₃`: the path `0 - 1 - 2` with the link `{0, 2}`, whose tree path is the whole path, so the
  link alone is feasible and the empty set is not.
* `triangle`: the triangle on `0`, `1` and `2`, which is not a tree; the path edges of the pair
  `{0, 1}` include the edge `{1, 2}` of the path `0 - 2 - 1`.
-/

open SimpleGraph Cslib.Algorithms.Lean.Approximation.WeightedTreeAugmentation

private theorem adj01 : (pathGraph 2).Adj 0 1 := by
  simp [pathGraph_adj]

private theorem pathGraph_two_edge {e : Sym2 (Fin 2)} (he : e ∈ (pathGraph 2).edgeSet) :
    e = s(0, 1) := by
  induction e using Sym2.ind with
  | h u v =>
    rw [mem_edgeSet, pathGraph_adj] at he
    fin_cases u <;> fin_cases v <;> first | rfl | exact Sym2.eq_swap | simp at he

/-- The path on two vertices with one link parallel to its only edge. -/
private def parallelLinks : GraphWithLinks (Fin 2) where
  graph := pathGraph 2
  links := {s(0, 1)}
  not_isDiag := by simp

private theorem parallelLinks_isTree : parallelLinks.graph.IsTree :=
  isTree_pathGraph.mpr two_ne_zero

/-- The same path with its link, as a tree with links. -/
private def parallelTree : TreeWithLinks (Fin 2) :=
  ⟨parallelLinks, parallelLinks_isTree⟩

/-- The same path with its link of weight `1`, as an instance. -/
private noncomputable def parallel : Instance (Fin 2) :=
  ⟨parallelLinks, fun _ ↦ 1⟩

private def parallelLink : parallelLinks.links :=
  ⟨s(0, 1), Finset.mem_singleton_self _⟩

private theorem parallel_link_eq (x : parallelLinks.links) : (x : Sym2 (Fin 2)) = s(0, 1) :=
  Finset.mem_singleton.mp (x.2 : (x : Sym2 (Fin 2)) ∈ ({s(0, 1)} : Finset (Sym2 (Fin 2))))

private theorem parallel_covers {e : Sym2 (Fin 2)} (he : e ∈ parallelLinks.graph.edgeSet) :
    e ∈ parallelLinks.pathEdges parallelLink := by
  rw [pathGraph_two_edge he, GraphWithLinks.mem_pathEdges]
  have h01 : parallelLinks.graph.Adj 0 1 := adj01
  refine ⟨0, 1, rfl, h01.toWalk, Walk.IsPath.of_adj h01, ?_⟩
  rw [Adj.toWalk, Walk.edges_cons, Walk.edges_nil]
  exact List.mem_singleton_self _

private theorem parallel_feasible : parallelLinks.IsFeasible Finset.univ := by
  rw [GraphWithLinks.isFeasible_iff]
  exact fun e he ↦ ⟨parallelLink, Finset.mem_univ _, parallel_covers he⟩

private theorem parallel_not_feasible_empty : ¬parallelLinks.IsFeasible ∅ := by
  rw [GraphWithLinks.isFeasible_iff]
  intro h
  obtain ⟨ℓ, hℓ, -⟩ := h s(0, 1) ((pathGraph 2).mem_edgeSet.mpr adj01)
  simp at hℓ

private theorem parallel_eq_univ_of_feasible {F : Finset parallelLinks.links}
    (hF : parallelLinks.IsFeasible F) : F = Finset.univ := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact absurd hF parallel_not_feasible_empty
  · refine Finset.eq_univ_of_forall fun x ↦ ?_
    have hxy : x = y := Subtype.ext ((parallel_link_eq x).trans (parallel_link_eq y).symm)
    exact hxy ▸ hy

/-- The link, as a second edge parallel to the only tree edge, makes the multigraph
2-edge-connected. -/
example : parallelTree.AugmentedTwoEdgeConnected Finset.univ :=
  (parallelTree.isFeasible_iff_augmentedTwoEdgeConnected _).mp parallel_feasible

/-- Without links, the only tree edge is a bridge. -/
example : ¬parallelTree.AugmentedTwoEdgeConnected ∅ := fun h ↦
  parallel_not_feasible_empty ((parallelTree.isFeasible_iff_augmentedTwoEdgeConnected _).mpr h)

/-- The link alone is optimal. -/
private theorem parallel_optimal : parallel.IsOptimal Finset.univ := by
  rw [Instance.isOptimal_iff]
  exact ⟨parallel_feasible, fun F' hF' ↦ (parallel_eq_univ_of_feasible hF').symm ▸ le_rfl⟩

/-- Optimality through the 2-edge-connectivity characterization. -/
example : parallel.AugmentedTwoEdgeConnected Finset.univ ∧
    ∀ F' : Finset parallel.links, parallel.AugmentedTwoEdgeConnected F' →
      ∑ ℓ ∈ Finset.univ, parallel.weight ℓ ≤ ∑ ℓ ∈ F', parallel.weight ℓ :=
  (parallel.isOptimal_iff_augmentedTwoEdgeConnected parallelLinks_isTree _).mp parallel_optimal

open Classical in
/-- The all-ones vector is feasible for the cut LP. -/
example : parallelLinks.IsCutLPFeasible fun _ ↦ 1 := by
  rw [GraphWithLinks.isCutLPFeasible_iff]
  refine ⟨fun _ ↦ zero_le_one, fun e he ↦ ?_⟩
  have hmem : parallelLink ∈
      Finset.univ.filter (fun ℓ : parallelLinks.links ↦ e ∈ parallelLinks.pathEdges ℓ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, parallel_covers he⟩
  exact Finset.single_le_sum (f := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) hmem

open Classical in
/-- The zero vector is not feasible for the cut LP. -/
example : ¬parallelLinks.IsCutLPFeasible fun _ ↦ 0 := by
  rw [GraphWithLinks.isCutLPFeasible_iff]
  rintro ⟨-, h⟩
  have h01 := h s(0, 1) ((pathGraph 2).mem_edgeSet.mpr adj01)
  rw [Finset.sum_const_zero] at h01
  exact not_le.mpr zero_lt_one h01

/-- The path `0 - 1 - 2` with one link `{0, 2}`. -/
private def path₃ : TreeWithLinks (Fin 3) where
  graph := pathGraph 3
  links := {s(0, 2)}
  not_isDiag := by simp
  isTree := isTree_pathGraph.mpr three_ne_zero

private theorem path₃_edge {e : Sym2 (Fin 3)} (he : e ∈ (pathGraph 3).edgeSet) :
    e = s(0, 1) ∨ e = s(1, 2) := by
  induction e using Sym2.ind with
  | h u v =>
    rw [mem_edgeSet, pathGraph_adj] at he
    fin_cases u <;> fin_cases v <;>
      first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | exact Or.inl Sym2.eq_swap
      | exact Or.inr Sym2.eq_swap
      | simp at he

private theorem path₃_feasible : path₃.IsFeasible Finset.univ := by
  rw [GraphWithLinks.isFeasible_iff]
  intro e he
  have h01 : path₃.graph.Adj 0 1 := (by simp [pathGraph_adj] : (pathGraph 3).Adj 0 1)
  have h12 : path₃.graph.Adj 1 2 := (by simp [pathGraph_adj] : (pathGraph 3).Adj 1 2)
  have hp : (Walk.cons h01 h12.toWalk).IsPath := by
    refine (Walk.IsPath.of_adj h12).cons ?_
    rw [Adj.toWalk, Walk.support_cons, Walk.support_nil]
    simp
  refine ⟨⟨s(0, 2), Finset.mem_singleton_self _⟩, Finset.mem_univ _, ?_⟩
  rw [GraphWithLinks.mem_pathEdges]
  refine ⟨0, 2, rfl, _, hp, ?_⟩
  rw [Adj.toWalk, Walk.edges_cons, Walk.edges_cons, Walk.edges_nil]
  rcases path₃_edge he with rfl | rfl <;> simp

private theorem path₃_not_feasible_empty : ¬path₃.IsFeasible ∅ := by
  rw [GraphWithLinks.isFeasible_iff]
  intro h
  obtain ⟨ℓ, hℓ, -⟩ := h s(0, 1) ((pathGraph 3).mem_edgeSet.mpr (by simp [pathGraph_adj]))
  simp at hℓ

/-- The link `{0, 2}` covers both edges of the path, so it makes the path 2-edge-connected. -/
example : path₃.AugmentedTwoEdgeConnected Finset.univ :=
  (path₃.isFeasible_iff_augmentedTwoEdgeConnected _).mp path₃_feasible

/-- Without links, the path is not 2-edge-connected. -/
example : ¬path₃.AugmentedTwoEdgeConnected ∅ := fun h ↦
  path₃_not_feasible_empty ((path₃.isFeasible_iff_augmentedTwoEdgeConnected _).mpr h)

/-- The triangle on three vertices, which is not a tree, with no links. -/
private def triangle : GraphWithLinks (Fin 3) where
  graph := ⊤
  links := ∅
  not_isDiag := by simp

/-- In the triangle, the path `0 - 2 - 1` puts the edge `{1, 2}` among the path edges of the pair
`{0, 1}`. -/
example : s(1, 2) ∈ triangle.pathEdges s(0, 1) := by
  have h02 : triangle.graph.Adj 0 2 := (by simp : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)
  have h21 : triangle.graph.Adj 2 1 := (by simp : (⊤ : SimpleGraph (Fin 3)).Adj 2 1)
  have hp : (Walk.cons h02 h21.toWalk).IsPath := by
    refine (Walk.IsPath.of_adj h21).cons ?_
    rw [Adj.toWalk, Walk.support_cons, Walk.support_nil]
    simp
  rw [GraphWithLinks.mem_pathEdges]
  refine ⟨0, 1, rfl, _, hp, ?_⟩
  rw [Adj.toWalk, Walk.edges_cons, Walk.edges_cons, Walk.edges_nil]
  simp [Sym2.eq_swap]
