/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.GeneralizedHypertreeDecompositions
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests for generalized hypertree decompositions

Queries over relations `R` and `S` (relations `0` and `1`), with variables `x, y, z = 0, 1, 2`:
* `Q(x) :- R(x, y, x), S(y, 7)` has the vertices `x, y` and the hyperedges `{x, y}` and `{y}`: the
  constant `7` contributes no vertex, and the repeated `x` counts once.
* The path query `Q() :- R(x, y), R(y, z)` has generalized hypertreewidth `1`. The two-node
  decomposition with bags `{x, y}` and `{y, z}` has width `1`, and every decomposition has width
  at least `1`, as some bag contains the hyperedge `{x, y}`. So the query lies in `GHW(1)` and not
  in `GHW(0)`.
* `Q(x) :- R(7)` has generalized hypertreewidth `0`: its only atom has no variable, and its head
  variable `x`, in no hyperedge, need not lie in any bag.
* `GHW(0) ⊂ GHW(1)`, the case `k = 0` that the source's statement leaves out, and `GHW(1) ⊂ GHW(3)`
  follow from `GHW_strictMono`, and `GHW(1) ⊂ GHW(2)` from `GHW_ssubset_succ`.
-/

@[expose] public section

namespace Cslib.Databases.GeneralizedHypertreeDecompositionsTests

open Cslib.Databases.GeneralizedHypertreewidth
open Cslib.Databases.ConjunctiveQueries.WithConstants

/-! ### The hypergraph of a query -/

/-- `Q(x) :- R(x, y, x), S(y, 7)`. -/
def mixedQuery : Query :=
  ⟨[.var 0], [(0, [.var 0, .var 1, .var 0]), (1, [.var 1, .const 7])]⟩

/-- The vertices of `Q(x) :- R(x, y, x), S(y, 7)` are its variables `x` and `y`. -/
theorem vertexSet_mixedQuery : mixedQuery.hypergraph.vertexSet = {0, 1} := by
  have h : mixedQuery.varOrder.toFinset = {0, 1} := by decide
  simp [Query.hypergraph, h]

/-- The hyperedges of `Q(x) :- R(x, y, x), S(y, 7)` are `{x, y}` and `{y}`. -/
theorem edgeSet_mixedQuery : mixedQuery.hypergraph.edgeSet = {{0, 1}, {1}} := by
  have h₁ : ([Term.var 0, .var 1, .var 0].flatMap Term.vars).toFinset = {0, 1} := by decide
  have h₂ : ([Term.var 1, .const 7].flatMap Term.vars).toFinset = {1} := by decide
  ext e
  simp only [Query.hypergraph, mixedQuery, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
    or_false, exists_eq_or_imp, exists_eq_left, h₁, h₂, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-! ### A query of generalized hypertreewidth one -/

/-- The path query `Q() :- R(x, y), R(y, z)`. -/
def pathQuery : Query :=
  ⟨[], [(0, [.var 0, .var 1]), (0, [.var 1, .var 2])]⟩

/-- The vertices of the path query are `x`, `y` and `z`. -/
theorem vertexSet_pathQuery : pathQuery.hypergraph.vertexSet = {0, 1, 2} := by
  have h : pathQuery.varOrder.toFinset = {0, 1, 2} := by decide
  simp [Query.hypergraph, h]

/-- The hyperedges of the path query are `{x, y}` and `{y, z}`. -/
theorem edgeSet_pathQuery : pathQuery.hypergraph.edgeSet = {{0, 1}, {1, 2}} := by
  have h₁ : ([Term.var 0, .var 1].flatMap Term.vars).toFinset = {0, 1} := by decide
  have h₂ : ([Term.var 1, .var 2].flatMap Term.vars).toFinset = {1, 2} := by decide
  ext e
  simp only [Query.hypergraph, pathQuery, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
    or_false, exists_eq_or_imp, exists_eq_left, h₁, h₂, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The two-node decomposition of the path query: the bags `{x, y}` and `{y, z}`, each covered by
the hyperedge of its atom. -/
def pathDecomposition : GeneralizedHypertreeDecomposition pathQuery.hypergraph where
  nodeCount := 2
  tree := ⊤
  isTree := SimpleGraph.pathGraph_two_eq_top ▸ SimpleGraph.isTree_pathGraph_add_one 1
  bag := ![{0, 1}, {1, 2}]
  bag_subset_vertexSet := by
    rw [vertexSet_pathQuery]
    intro s
    fin_cases s <;> simp
  edgeCover := ![{{0, 1}}, {{1, 2}}]
  edgeCover_subset_edgeSet := by
    rw [edgeSet_pathQuery]
    intro s
    fin_cases s <;> simp
  edge_subset_bag := by
    rw [edgeSet_pathQuery]
    rintro e (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  connected := fun _ _ => by simp
  bag_subset_sUnion_edgeCover := by
    intro s
    fin_cases s <;> simp

/-- Every generalized hypertree decomposition of the path query has width at least one: some bag
contains the hyperedge `{x, y}`, and covering it takes a hyperedge. -/
theorem one_le_width_pathQuery (D : GeneralizedHypertreeDecomposition pathQuery.hypergraph) :
    1 ≤ D.width := by
  obtain ⟨s, hs⟩ := D.edge_subset_bag {0, 1} (by simp [edgeSet_pathQuery])
  obtain ⟨e, he, -⟩ := D.bag_subset_sUnion_edgeCover s (hs (Set.mem_insert 0 _))
  exact (Finset.card_pos.mpr ⟨e, he⟩).trans_le
    (Finset.le_sup (f := fun s => (D.edgeCover s).card) (Finset.mem_univ s))

/-- The two-node decomposition of the path query has width one. -/
theorem width_pathDecomposition : pathDecomposition.width = 1 := by
  refine le_antisymm (Finset.sup_le fun s _ => ?_) (one_le_width_pathQuery _)
  fin_cases s <;> simp [pathDecomposition]

/-- The path query has generalized hypertreewidth exactly one. -/
theorem generalizedHypertreewidth_pathQuery : pathQuery.generalizedHypertreewidth = 1 := by
  refine le_antisymm (Nat.sInf_le ⟨pathDecomposition, width_pathDecomposition⟩) ?_
  obtain ⟨D, hD⟩ :=
    (generalizedHypertreewidth_isLeast pathQuery.hypergraph (Finset.finite_toSet _)).1
  exact (one_le_width_pathQuery D).trans hD.le

/-- The path query lies in `GHW(1)` and not in `GHW(0)`. -/
theorem pathQuery_mem_GHW_one_not_mem_GHW_zero : pathQuery ∈ GHW 1 ∧ pathQuery ∉ GHW 0 := by
  simp [GHW, generalizedHypertreewidth_pathQuery]

/-! ### A query of generalized hypertreewidth zero -/

/-- `Q(x) :- R(7)`: the head variable `x` occurs in no atom. -/
def isolatedQuery : Query :=
  ⟨[.var 0], [(0, [.const 7])]⟩

/-- A one-node decomposition of `Q(x) :- R(7)` with an empty bag and no covering hyperedge: the
only hyperedge is empty, and the isolated vertex `x` lies in no bag. -/
def isolatedDecomposition : GeneralizedHypertreeDecomposition isolatedQuery.hypergraph where
  nodeCount := 1
  tree := ⊥
  isTree := .of_subsingleton
  bag := fun _ => ∅
  bag_subset_vertexSet := fun _ => Set.empty_subset _
  edgeCover := fun _ => ∅
  edgeCover_subset_edgeSet := fun _ => by simp
  edge_subset_bag := by
    intro e he
    refine ⟨0, ?_⟩
    simpa [Query.hypergraph, isolatedQuery, Term.vars] using he
  connected := fun _ _ => .of_subsingleton
  bag_subset_sUnion_edgeCover := fun _ => Set.empty_subset _

/-- `Q(x) :- R(7)` has generalized hypertreewidth zero. -/
theorem generalizedHypertreewidth_isolatedQuery : isolatedQuery.generalizedHypertreewidth = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨isolatedDecomposition, by
    simp [GeneralizedHypertreeDecomposition.width, isolatedDecomposition]⟩)

/-! ### The hierarchy -/

/-- `GHW(0) ⊂ GHW(1)`: the case `k = 0`, which the source's statement leaves out. -/
theorem GHW_zero_ssubset_GHW_one : GHW 0 ⊂ GHW 1 :=
  GHW_strictMono zero_lt_one

/-- `GHW(1) ⊂ GHW(3)`: the classes of non-consecutive widths. -/
theorem GHW_one_ssubset_GHW_three : GHW 1 ⊂ GHW 3 :=
  GHW_strictMono (by decide)

/-- `GHW(1) ⊂ GHW(2)`: the source's statement at its least `k`. -/
theorem GHW_one_ssubset_GHW_two : GHW 1 ⊂ GHW 2 :=
  GHW_ssubset_succ 1 le_rfl

end Cslib.Databases.GeneralizedHypertreeDecompositionsTests
