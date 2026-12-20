/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.CladeSizeMetaconcept
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the clade size metaconcept

Three rooted trees, with their arcs pointing away from the root `0`:

* the caterpillar with three leaves, with arcs `0 → 1`, `0 → 2`, `1 → 3`, `1 → 4`: its leaves are
  `2`, `3`, `4`, its internal vertices `0` and `1`, with clade sizes `3` and `2`. With `f = id`
  the metaconcept is the Sackin index `3 + 2 = 5`, and the clade size sequence has the `n - 1 = 2`
  entries of a binary tree;
* the star with three leaves, with arcs `0 → 1`, `0 → 2`, `0 → 3`: its one internal vertex, the
  root, has clade size `3`, so the metaconcept with `f = id` is `3` and the sequence has a single
  entry;
* the tree with one vertex, which is both root and leaf: the sequence is empty and the
  metaconcept is `0` for every `f`.
-/

namespace DomainsTest.Biology.Phylogenetics.CladeSizeMetaconcept

open WantedExt.Biology.CladeSizeMetaconceptWanted
open scoped BigOperators

-- A vertex whose parents form a one-element set has a single parent.
private theorem existsUnique_of_card {m : ℕ} {G : Digraph (Fin m)} [DecidableRel G.Adj]
    {v : Fin m} (h : (Finset.univ.filter fun u => G.Adj u v).card = 1) : ∃! u, G.Adj u v := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
  refine ⟨p, ?_, fun y hy => ?_⟩
  · have hm : p ∈ Finset.univ.filter fun u => G.Adj u v := by
      rw [hp]
      exact Finset.mem_singleton_self p
    exact (Finset.mem_filter.1 hm).2
  · have hm : y ∈ Finset.univ.filter fun u => G.Adj u v :=
      Finset.mem_filter.2 ⟨Finset.mem_univ y, hy⟩
    rw [hp] at hm
    exact Finset.mem_singleton.1 hm

/-! ### The caterpillar with three leaves -/

/-- The caterpillar's arcs: `0 → 1`, `0 → 2`, `1 → 3`, `1 → 4`. -/
private def catGraph : Digraph (Fin 5) where
  Adj u v := (u, v) ∈ [(0, 1), (0, 2), (1, 3), (1, 4)]

private instance : DecidableRel catGraph.Adj := fun u v => by
  simp only [catGraph]
  infer_instance

private theorem cat01 : catGraph.Adj 0 1 := by decide
private theorem cat02 : catGraph.Adj 0 2 := by decide
private theorem cat13 : catGraph.Adj 1 3 := by decide
private theorem cat14 : catGraph.Adj 1 4 := by decide

/-- Reachability in the caterpillar, as an explicit pair list. -/
private def catReachList : List (Fin 5 × Fin 5) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 3), (1, 4), (2, 2), (3, 3), (4, 4)]

private theorem catReach_mem {u v : Fin 5} (h : Relation.ReflTransGen catGraph.Adj u v) :
    (u, v) ∈ catReachList := by
  induction h
  case refl => fin_cases u <;> decide
  case tail b c _ h2 ih =>
    revert ih h2
    fin_cases u <;> fin_cases b <;> fin_cases c <;> decide

private theorem catReach_iff (u v : Fin 5) :
    Relation.ReflTransGen catGraph.Adj u v ↔ (u, v) ∈ catReachList := by
  refine ⟨catReach_mem, fun h => ?_⟩
  simp only [catReachList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single cat01
  · exact Relation.ReflTransGen.single cat02
  · exact (Relation.ReflTransGen.single cat01).tail cat13
  · exact (Relation.ReflTransGen.single cat01).tail cat14
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single cat13
  · exact Relation.ReflTransGen.single cat14
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.refl

-- The caterpillar's leaves, for any decidability instance of its arcs.
private theorem catLeaves (inst : DecidableRel catGraph.Adj) :
    @Digraph.leaves _ catGraph _ inst = {2, 3, 4} := by
  ext v
  rw [Digraph.mem_leaves]
  clear inst
  fin_cases v <;> decide

private theorem catIsTree : catGraph.IsRootedTree 0 := by
  have hparents : ∀ v : Fin 5, v ≠ 0 →
      (Finset.univ.filter fun u => catGraph.Adj u v).card = 1 := by
    decide
  rw [Digraph.isRootedTree_iff]
  refine ⟨by decide, fun v hv => existsUnique_of_card (hparents v hv), fun v => ?_⟩
  rw [catReach_iff]
  fin_cases v <;> decide

/-- The caterpillar with three leaves, as a rooted tree. -/
private abbrev cat3 : RootedTree 3 where
  vertexCount := 5
  graph := catGraph
  root := 0
  isRootedTree := catIsTree
  noUnary v := by
    have h : children catGraph v = Finset.univ.filter (catGraph.Adj v) := by
      ext w
      simp [children]
    rw [h]
    clear h
    revert v
    decide
  leafCount := by
    rw [catLeaves]
    rfl

private theorem catInternal : internalVertices cat3 = {0, 1} := by
  unfold internalVertices
  rw [catLeaves]
  decide

-- The leaves below `v` in the caterpillar, for any decidability instances.
private theorem catBelow (inst : DecidableRel catGraph.Adj) (v : Fin 5)
    (p : DecidablePred (Relation.ReflTransGen catGraph.Adj v)) :
    @Finset.filter _ (Relation.ReflTransGen catGraph.Adj v) p (@Digraph.leaves _ catGraph _ inst) =
      ({2, 3, 4} : Finset (Fin 5)).filter fun x => (v, x) ∈ catReachList := by
  rw [catLeaves]
  ext x
  rw [Finset.mem_filter, Finset.mem_filter, catReach_iff]

private theorem catClade0 : cladeSize cat3 0 = 3 := by
  unfold cladeSize
  rw [catBelow]
  decide

private theorem catClade1 : cladeSize cat3 1 = 2 := by
  unfold cladeSize
  rw [catBelow]
  decide

/-- With `f = id` the metaconcept of the caterpillar with three leaves is its Sackin index
`3 + 2 = 5`. -/
example : (cladeSizeMetaconcept 3 (by norm_num)).statistic (fun x => x.val) (treeShape cat3) =
    5 := by
  rw [(cladeSizeMetaconcept 3 (by norm_num)).statistic_internal]
  dsimp only
  rw [Finset.sum_attach (internalVertices cat3) (fun v => (cladeSize cat3 v : ℝ)), catInternal,
    Finset.sum_pair (by decide), catClade0, catClade1]
  norm_num

/-- The caterpillar is binary: its clade size sequence has `n - 1 = 2` entries. -/
example : ((cladeSizeMetaconcept 3 (by norm_num)).sequence (treeShape cat3)).length = 2 := by
  have h := congrArg Multiset.card
    ((cladeSizeMetaconcept 3 (by norm_num)).sequence_multiset cat3)
  rw [Multiset.coe_card, Multiset.card_map, Finset.attach_val, Multiset.card_attach,
    Finset.card_val, catInternal] at h
  rw [h]
  rfl

/-! ### The star with three leaves -/

/-- The star's arcs: `0 → 1`, `0 → 2`, `0 → 3`. -/
private def starGraph : Digraph (Fin 4) where
  Adj u v := u = 0 ∧ v ≠ 0

private instance : DecidableRel starGraph.Adj := fun u v => by
  simp only [starGraph]
  infer_instance

private theorem starLeaves (inst : DecidableRel starGraph.Adj) :
    @Digraph.leaves _ starGraph _ inst = {1, 2, 3} := by
  ext v
  rw [Digraph.mem_leaves]
  clear inst
  fin_cases v <;> decide

private theorem starReach (v : Fin 4) : Relation.ReflTransGen starGraph.Adj 0 v := by
  by_cases hv : v = 0
  · rw [hv]
  · exact Relation.ReflTransGen.single ⟨rfl, hv⟩

private theorem starIsTree : starGraph.IsRootedTree 0 := by
  have hparents : ∀ v : Fin 4, v ≠ 0 →
      (Finset.univ.filter fun u => starGraph.Adj u v).card = 1 := by
    decide
  rw [Digraph.isRootedTree_iff]
  exact ⟨by decide, fun v hv => existsUnique_of_card (hparents v hv), starReach⟩

/-- The star with three leaves, as a rooted tree. -/
private abbrev star3 : RootedTree 3 where
  vertexCount := 4
  graph := starGraph
  root := 0
  isRootedTree := starIsTree
  noUnary v := by
    have h : children starGraph v = Finset.univ.filter (starGraph.Adj v) := by
      ext w
      simp [children]
    rw [h]
    clear h
    revert v
    decide
  leafCount := by
    rw [starLeaves]
    rfl

private theorem starInternal : internalVertices star3 = {0} := by
  unfold internalVertices
  rw [starLeaves]
  decide

private theorem starClade0 : cladeSize star3 0 = 3 := by
  unfold cladeSize
  rw [starLeaves]
  have h : ∀ p : DecidablePred (Relation.ReflTransGen starGraph.Adj 0),
      @Finset.filter _ _ p ({1, 2, 3} : Finset (Fin 4)) = {1, 2, 3} :=
    fun p => @Finset.filter_true_of_mem _ _ p _ fun x _ => starReach x
  rw [h]
  rfl

/-- With `f = id` the metaconcept of the star with three leaves is the clade size `3` of its
root. -/
example : (cladeSizeMetaconcept 3 (by norm_num)).statistic (fun x => x.val) (treeShape star3) =
    3 := by
  rw [(cladeSizeMetaconcept 3 (by norm_num)).statistic_internal]
  dsimp only
  rw [Finset.sum_attach (internalVertices star3) (fun v => (cladeSize star3 v : ℝ)),
    starInternal, Finset.sum_singleton, starClade0]
  norm_num

/-- The star's clade size sequence has a single entry. -/
example : ((cladeSizeMetaconcept 3 (by norm_num)).sequence (treeShape star3)).length = 1 := by
  have h := congrArg Multiset.card
    ((cladeSizeMetaconcept 3 (by norm_num)).sequence_multiset star3)
  rw [Multiset.coe_card, Multiset.card_map, Finset.attach_val, Multiset.card_attach,
    Finset.card_val, starInternal] at h
  rw [h]
  rfl

/-! ### The tree with one vertex -/

/-- The tree with one vertex and no arc. -/
private def pointGraph : Digraph (Fin 1) where
  Adj _ _ := False

private theorem pointIsTree : pointGraph.IsRootedTree 0 := by
  rw [Digraph.isRootedTree_iff]
  refine ⟨fun _ h => h, fun v hv => absurd (Subsingleton.elim v 0) hv, fun v => ?_⟩
  rw [Subsingleton.elim v 0]

/-- The tree with one vertex, as a rooted tree with one leaf. -/
private abbrev point1 : RootedTree 1 where
  vertexCount := 1
  graph := pointGraph
  root := 0
  isRootedTree := pointIsTree
  noUnary v := by
    have h : children pointGraph v = ∅ := by
      ext w
      simp [children, pointGraph]
    rw [h]
    decide
  leafCount := by
    have h : ∀ inst : DecidableRel pointGraph.Adj, @Digraph.leaves _ pointGraph _ inst =
        Finset.univ := fun _ =>
      Finset.eq_univ_of_forall fun _ => Digraph.mem_leaves.2 fun _ h => h
    rw [h]
    rfl

/-- With one leaf the clade size sequence is empty and the metaconcept vanishes, for every `f`. -/
example (f : RealGeTwo → ℝ) :
    (cladeSizeMetaconcept 1 le_rfl).sequence (treeShape point1) = [] ∧
      (cladeSizeMetaconcept 1 le_rfl).statistic f (treeShape point1) = 0 :=
  ⟨((cladeSizeMetaconcept 1 le_rfl).singleton rfl point1).2.2.1,
    ((cladeSizeMetaconcept 1 le_rfl).singleton rfl point1).2.2.2 f⟩

end DomainsTest.Biology.Phylogenetics.CladeSizeMetaconcept
