/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Phylogenetics.TreeMetrizableHGTNetworks
import DomainsTest.Biology.Phylogenetics.TreeOfBlobs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for tree-metrizable HGT networks

Four networks witness that the structures are satisfiable.

* `rootTransferNetwork` is an HGT network on two taxa with one transfer arc. Its root $\rho$ has
  two children $u$ and $r$; $u$ has the leaf $x_0$ as its tree child and sends a transfer arc to
  the reticulation vertex $r$, whose child is the leaf $x_1$. The time function takes the value $0$
  at $\rho$, $1$ at $u$ and $r$, and $2$ at the leaves. The tests check every condition of the
  structure, that the network is not a tree, that its tree arcs form a choice of parents, the
  clusters along its tree arcs, and that its transfer arc, which joins the two arcs at the root,
  is not non-trivial.
* `caterpillarNetwork4` is a caterpillar network on the four taxa $0, 1, 2, 3$ (written
  $x_1, \dots, x_4$): its underlying tree is the caterpillar $(((x_1, x_2), x_3), x_4)$, a transfer
  arc runs from the arc ending at $x_1$ to the arc ending at $x_4$, and a second one from the arc
  ending at $x_2$ to the arc ending at $x_4$, attached above the first. The tests check every
  condition of the structure and of a caterpillar network, that exactly two of its transfer arcs
  are non-trivial, and that it is level-2: each of its biconnected components contains at most two
  transfer arcs.
* `caterpillarTree4` is the caterpillar tree $(((x_1, x_2), x_3), x_4)$ on the same taxa. The tests
  check every condition of the structure, its clusters, and that `caterpillarNetwork4` displays it.
* `cherryTree` is the tree on two taxa: a root with two leaves. The tests check every condition of
  the structure, that it is a tree, that it displays itself and is metrizable on itself, and that
  it is tree-metrizable.
-/

open Graph Domains.Biology.Phylogenetics.TreeOfBlobs
open Domains.Biology.Phylogenetics.TreeMetrizableHGTNetworks

namespace DomainsTest.Biology.Phylogenetics.TreeMetrizableHGTNetworks

/-! ### A transfer arc between the two arcs at the root -/

/-- Tails of the arcs of `rootTransferNetwork`: the vertices are `0 = ρ`, `1 = u`, `2 = r` and the
leaves `3` and `4`. -/
def rtSrc : Fin 5 → Fin 5 := ![0, 0, 1, 1, 2]

/-- Heads of the arcs of `rootTransferNetwork`; arc `3` is the transfer arc from `u` to `r`. -/
def rtTgt : Fin 5 → Fin 5 := ![1, 2, 3, 2, 4]

/-- The root network: a root with two tree children, one of which sends a transfer arc to the other,
each above one leaf. -/
def rootTransferNetwork : HGTNetwork (Fin 2) (Fin 5) (Fin 5) where
  src := rtSrc
  tgt := rtTgt
  root := 0
  leaf := ![3, 4]
  leaf_injective := by decide
  mem_range_leaf := by
    simp only [Nat.card_eq_fintype_card, Set.mem_range]
    decide
  indeg_root := by
    simp only [Nat.card_eq_fintype_card]
    decide
  outdeg_root := by
    simp only [Nat.card_eq_fintype_card]
    decide
  degree_cases := by
    simp only [Nat.card_eq_fintype_card]
    decide
  acyclic := DomainsTest.Biology.Phylogenetics.TreeOfBlobs.acyclic_of_lt rtSrc rtTgt (by decide)
  IsTransfer e := e = 3
  card_tgt_of_isTransfer := by
    simp only [Nat.card_eq_fintype_card]
    decide
  existsUnique_isTransfer := by
    simp only [Nat.card_eq_fintype_card]
    intro v hv
    refine ⟨3, ⟨?_, rfl⟩, fun e he ↦ he.2⟩
    revert v
    decide
  exists_tree_arc := by
    simp only [Set.mem_range]
    decide
  exists_time := by
    refine ⟨![0, 1, 1, 2, 2], fun e ↦ ?_⟩
    fin_cases e <;> norm_num [rtSrc, rtTgt]

theorem rt_mem_treeArcs (e : Fin 5) : e ∈ rootTransferNetwork.treeArcs ↔ e ≠ 3 :=
  Iff.rfl

theorem rt_src : rootTransferNetwork.src = rtSrc := rfl

theorem rt_tgt : rootTransferNetwork.tgt = rtTgt := rfl

theorem rt_leaf : rootTransferNetwork.leaf = ![3, 4] := rfl

/-- `rootTransferNetwork` is not a tree. -/
example : ¬ rootTransferNetwork.IsTree := fun h ↦ (HGTNetwork.isTree_iff _).1 h 3 rfl

/-- In `rootTransferNetwork`, every vertex other than the root is the head of exactly one tree
arc. -/
example : rootTransferNetwork.IsChoice rootTransferNetwork.treeArcs := by
  rw [HGTNetwork.isChoice_iff]
  intro v hv
  simp only [rt_mem_treeArcs, rt_tgt]
  fin_cases v
  · exact absurd rfl hv
  · exact ⟨0, ⟨by decide, rfl⟩, fun e he ↦ by revert e he; decide⟩
  · exact ⟨1, ⟨by decide, rfl⟩, fun e he ↦ by revert e he; decide⟩
  · exact ⟨2, ⟨by decide, rfl⟩, fun e he ↦ by revert e he; decide⟩
  · exact ⟨4, ⟨by decide, rfl⟩, fun e he ↦ by revert e he; decide⟩

/-- Descent along tree arcs in `rootTransferNetwork` from a vertex other than the root reaches only
that vertex and, from `u` or `r`, its leaf. -/
theorem descends_treeArcs_iff {a v : Fin 5} (ha : a ≠ 0) :
    rootTransferNetwork.Descends rootTransferNetwork.treeArcs a v ↔
      v = a ∨ (a = 1 ∧ v = 3) ∨ (a = 2 ∧ v = 4) := by
  rw [HGTNetwork.descends_iff]
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | tail hab hstep ih =>
      obtain ⟨e, he, rfl, rfl⟩ := hstep
      clear hab
      rw [rt_mem_treeArcs] at he
      rw [rt_src] at ih
      rw [rt_tgt]
      revert ih he ha
      revert e a
      decide
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨2, (rt_mem_treeArcs 2).2 (by decide), rfl, rfl⟩
    · exact Relation.ReflTransGen.single ⟨4, (rt_mem_treeArcs 4).2 (by decide), rfl, rfl⟩

/-- The leaves of the underlying tree below `u` are `{x₀}`. -/
example : rootTransferNetwork.cluster rootTransferNetwork.treeArcs 1 = {0} := by
  ext x
  rw [HGTNetwork.mem_cluster, descends_treeArcs_iff (by decide), rt_leaf, Set.mem_singleton_iff]
  fin_cases x <;> decide

/-- The leaves of the underlying tree below the reticulation vertex `r` are `{x₁}`. -/
example : rootTransferNetwork.cluster rootTransferNetwork.treeArcs 2 = {1} := by
  ext x
  rw [HGTNetwork.mem_cluster, descends_treeArcs_iff (by decide), rt_leaf, Set.mem_singleton_iff]
  fin_cases x <;> decide

/-- Both leaves descend from the root along tree arcs. -/
theorem rt_cluster_root :
    rootTransferNetwork.cluster rootTransferNetwork.treeArcs 0 = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  rw [HGTNetwork.mem_cluster, HGTNetwork.descends_iff]
  fin_cases x
  · exact .head ⟨0, (rt_mem_treeArcs 0).2 (by decide), rfl, rfl⟩
      (.single ⟨2, (rt_mem_treeArcs 2).2 (by decide), rfl, rfl⟩)
  · exact .head ⟨1, (rt_mem_treeArcs 1).2 (by decide), rfl, rfl⟩
      (.single ⟨4, (rt_mem_treeArcs 4).2 (by decide), rfl, rfl⟩)

/-- The clusters along the tree arcs of `rootTransferNetwork` are `{x₀}`, `{x₁}` and both taxa. -/
theorem rt_clusters :
    rootTransferNetwork.clusters rootTransferNetwork.treeArcs = {Set.univ, {0}, {1}} := by
  have hc : ∀ v : Fin 5, v ≠ 0 → rootTransferNetwork.cluster rootTransferNetwork.treeArcs v =
      {x | ![(3 : Fin 5), 4] x = v ∨ (v = 1 ∧ ![(3 : Fin 5), 4] x = 3) ∨
        (v = 2 ∧ ![(3 : Fin 5), 4] x = 4)} := fun v hv ↦ by
    ext x
    rw [HGTNetwork.mem_cluster, descends_treeArcs_iff hv, rt_leaf]
    rfl
  ext C
  simp only [HGTNetwork.mem_clusters, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, v, rfl⟩
    fin_cases v
    · exact Or.inl rt_cluster_root
    · rw [hc _ (by decide)]
      exact Or.inr (Or.inl (by ext x; fin_cases x <;> decide))
    · rw [hc _ (by decide)]
      exact Or.inr (Or.inr (by ext x; fin_cases x <;> decide))
    · rw [hc _ (by decide)]
      exact Or.inr (Or.inl (by ext x; fin_cases x <;> decide))
    · rw [hc _ (by decide)]
      exact Or.inr (Or.inr (by ext x; fin_cases x <;> decide))
  · rintro (rfl | rfl | rfl)
    · exact ⟨Set.univ_nonempty, 0, rt_cluster_root⟩
    · exact ⟨Set.singleton_nonempty _, 1, by rw [hc 1 (by decide)]; ext x; fin_cases x <;> decide⟩
    · exact ⟨Set.singleton_nonempty _, 2, by rw [hc 2 (by decide)]; ext x; fin_cases x <;> decide⟩

/-- In `rootTransferNetwork`, each leaf is a child cluster of the set of both taxa. -/
theorem rt_isChildCluster (i : Fin 2) :
    IsChildCluster (rootTransferNetwork.clusters rootTransferNetwork.treeArcs) Set.univ {i} := by
  rw [rt_clusters]
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · fin_cases i
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · refine ⟨Subtype.mk_lt_mk.2 (Set.ssubset_univ_iff.2 fun h ↦ ?_), fun c hic hcu ↦ ?_⟩
    · have := h ▸ Set.mem_univ (1 - i)
      fin_cases i <;> simp at this
    · obtain ⟨c, hc⟩ := c
      have hic' := Subtype.mk_lt_mk.1 hic
      have hcu' := Subtype.mk_lt_mk.1 hcu
      rcases hc with rfl | rfl | rfl
      · exact lt_irrefl _ hcu'
      · fin_cases i
        · exact lt_irrefl _ hic'
        · exact absurd (hic'.subset (Set.mem_singleton _)) (by decide)
      · fin_cases i
        · exact absurd (hic'.subset (Set.mem_singleton _)) (by decide)
        · exact lt_irrefl _ hic'

/-- The transfer arc of `rootTransferNetwork`, which joins the two arcs at the root, is not
non-trivial. -/
example : ¬ rootTransferNetwork.IsNontrivialTransfer 3 := by
  rw [HGTNetwork.isNontrivialTransfer_iff, rt_src, rt_tgt]
  rintro ⟨-, hnot⟩
  have h1 : rootTransferNetwork.cluster rootTransferNetwork.treeArcs (rtSrc 3) = {0} := by
    ext x
    rw [HGTNetwork.mem_cluster, show rtSrc 3 = 1 from rfl, descends_treeArcs_iff (by decide),
      rt_leaf, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have h2 : rootTransferNetwork.cluster rootTransferNetwork.treeArcs (rtTgt 3) = {1} := by
    ext x
    rw [HGTNetwork.mem_cluster, show rtTgt 3 = 2 from rfl, descends_treeArcs_iff (by decide),
      rt_leaf, Set.mem_singleton_iff]
    fin_cases x <;> decide
  rw [h1, h2] at hnot
  exact hnot (Or.inr (Or.inr (Or.inl ⟨Set.univ, rt_isChildCluster 0, rt_isChildCluster 1⟩)))

/-! ### A caterpillar network on four taxa -/

/-- Tails of the arcs of `caterpillarNetwork4`. The vertices are the root `0`, the parent `1` of
`x₃`, the parent `2` of the cherry, the tails `3` and `4` of the transfer arcs on the arcs ending at
`x₁` and `x₂`, the heads `5` (upper) and `6` (lower) of the transfer arcs on the arc ending at
`x₄`, and the leaves `7, 8, 9, 10`. Arcs `10` and `11` are the transfer arcs. -/
def cnSrc : Fin 12 → Fin 11 := ![0, 0, 1, 1, 2, 2, 3, 4, 5, 6, 3, 4]

/-- Heads of the arcs of `caterpillarNetwork4`. -/
def cnTgt : Fin 12 → Fin 11 := ![1, 5, 2, 9, 3, 4, 7, 8, 6, 10, 6, 5]

/-- The parent of each vertex of `caterpillarNetwork4` along tree arcs; the root is its own. -/
def cnParent : Fin 11 → Fin 11 := ![0, 0, 1, 2, 2, 0, 5, 3, 4, 1, 6]

/-- A caterpillar network on four taxa. -/
def caterpillarNetwork4 : HGTNetwork (Fin 4) (Fin 11) (Fin 12) where
  src := cnSrc
  tgt := cnTgt
  root := 0
  leaf := ![7, 8, 9, 10]
  leaf_injective := by decide
  mem_range_leaf := by
    simp only [Nat.card_eq_fintype_card, Set.mem_range]
    decide
  indeg_root := by
    simp only [Nat.card_eq_fintype_card]
    decide
  outdeg_root := by
    simp only [Nat.card_eq_fintype_card]
    decide
  degree_cases := by
    simp only [Nat.card_eq_fintype_card]
    decide
  acyclic := DomainsTest.Biology.Phylogenetics.TreeOfBlobs.acyclic_of_lt cnSrc cnTgt (by decide)
  IsTransfer e := e = 10 ∨ e = 11
  card_tgt_of_isTransfer := by
    simp only [Nat.card_eq_fintype_card]
    decide
  existsUnique_isTransfer := by
    simp only [Nat.card_eq_fintype_card]
    intro v hv
    have hv' : v = 5 ∨ v = 6 := by revert v; decide
    rcases hv' with rfl | rfl
    · exact ⟨11, ⟨rfl, Or.inr rfl⟩, fun e he ↦ by revert e he; decide⟩
    · exact ⟨10, ⟨rfl, Or.inl rfl⟩, fun e he ↦ by revert e he; decide⟩
  exists_tree_arc := by
    simp only [Set.mem_range]
    decide
  exists_time := by
    refine ⟨![0, 1, 2, 4, 3, 3, 4, 5, 5, 5, 5], fun e ↦ ?_⟩
    fin_cases e <;> norm_num [cnSrc, cnTgt]

theorem cn_mem_treeArcs (e : Fin 12) :
    e ∈ caterpillarNetwork4.treeArcs ↔ ¬ (e = 10 ∨ e = 11) :=
  Iff.rfl

theorem cn_src : caterpillarNetwork4.src = cnSrc := rfl

theorem cn_tgt : caterpillarNetwork4.tgt = cnTgt := rfl

theorem cn_leaf : caterpillarNetwork4.leaf = ![7, 8, 9, 10] := rfl

/-- `a` is `v` or one of its ancestors along tree arcs, found within four steps up. -/
def cnAnc (a v : Fin 11) : Bool :=
  (List.range 5).any fun k ↦ cnParent^[k] v == a

/-- Descent along tree arcs in `caterpillarNetwork4` is the ancestor relation of `cnParent`. -/
theorem cn_descends_iff (a v : Fin 11) :
    caterpillarNetwork4.Descends caterpillarNetwork4.treeArcs a v ↔ cnAnc a v = true := by
  rw [HGTNetwork.descends_iff]
  constructor
  · intro h
    induction h with
    | refl => revert a; decide
    | tail hab hstep ih =>
      obtain ⟨e, he, rfl, rfl⟩ := hstep
      clear hab
      rw [cn_mem_treeArcs] at he
      rw [cn_src] at ih
      rw [cn_tgt]
      revert ih he
      revert e a
      decide
  · intro h
    obtain ⟨k, -, hk⟩ := List.any_eq_true.1 h
    rw [beq_iff_eq] at hk
    clear h
    have hstep : ∀ v : Fin 11,
        v = 0 ∨ ∃ e, ¬ (e = 10 ∨ e = 11) ∧ cnSrc e = cnParent v ∧ cnTgt e = v := by
      decide
    induction k generalizing v with
    | zero => exact hk ▸ Relation.ReflTransGen.refl
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      rcases hstep v with rfl | ⟨e, he, hs, ht⟩
      · exact ih 0 hk
      · exact (ih _ hk).tail ⟨e, (cn_mem_treeArcs e).2 he, hs, ht⟩

/-- The clusters along tree arcs of `caterpillarNetwork4`. -/
theorem cn_cluster_eq (v : Fin 11) :
    caterpillarNetwork4.cluster caterpillarNetwork4.treeArcs v =
      {x | cnAnc v (![7, 8, 9, 10] x) = true} := by
  ext x
  rw [HGTNetwork.mem_cluster, cn_descends_iff, cn_leaf]
  rfl

/-- `caterpillarNetwork4` is a caterpillar network. -/
theorem isCaterpillarNetwork_caterpillarNetwork4 : caterpillarNetwork4.IsCaterpillarNetwork := by
  refine ⟨by decide, ?_, ![10, 11], by decide, ?_, ?_, ?_⟩
  · ext C
    simp only [HGTNetwork.mem_clusters, cn_cluster_eq, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, v, rfl⟩
      fin_cases v
      · exact Or.inl ⟨3, by decide, by decide, by ext x; fin_cases x <;> decide⟩
      · exact Or.inl ⟨2, by decide, by decide, by ext x; fin_cases x <;> decide⟩
      · exact Or.inl ⟨1, by decide, by decide, by ext x; fin_cases x <;> decide⟩
      · exact Or.inr ⟨0, by ext x; fin_cases x <;> decide⟩
      · exact Or.inr ⟨1, by ext x; fin_cases x <;> decide⟩
      · exact Or.inr ⟨3, by ext x; fin_cases x <;> decide⟩
      · exact Or.inr ⟨3, by ext x; fin_cases x <;> decide⟩
      · exact Or.inr ⟨0, by ext x; fin_cases x <;> decide⟩
      · exact Or.inr ⟨1, by ext x; fin_cases x <;> decide⟩
      · exact Or.inr ⟨2, by ext x; fin_cases x <;> decide⟩
      · exact Or.inr ⟨3, by ext x; fin_cases x <;> decide⟩
    · rintro (⟨k, hk1, hk2, rfl⟩ | ⟨i, rfl⟩)
      · refine ⟨⟨0, Nat.zero_le _⟩, ?_⟩
        obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        · exact ⟨2, by ext x; fin_cases x <;> decide⟩
        · exact ⟨1, by ext x; fin_cases x <;> decide⟩
        · exact ⟨0, by ext x; fin_cases x <;> decide⟩
      · refine ⟨⟨i, rfl⟩, ?_⟩
        fin_cases i
        · exact ⟨7, by ext x; fin_cases x <;> decide⟩
        · exact ⟨8, by ext x; fin_cases x <;> decide⟩
        · exact ⟨9, by ext x; fin_cases x <;> decide⟩
        · exact ⟨10, by ext x; fin_cases x <;> decide⟩
  · intro e
    change (e = 10 ∨ e = 11) ↔ e ∈ Set.range ![(10 : Fin 12), 11]
    simp only [Set.mem_range]
    revert e
    decide
  · intro i
    rw [cn_cluster_eq, cn_cluster_eq, cn_src, cn_tgt]
    constructor <;> (ext x; revert x i; decide)
  · intro i j hij
    rw [cn_descends_iff, cn_tgt]
    revert i j
    decide

/-- Exactly two transfer arcs of `caterpillarNetwork4` are non-trivial. -/
example : caterpillarNetwork4.nontrivialCount = 2 :=
  isCaterpillarNetwork_caterpillarNetwork4.nontrivialCount_eq

/-- `caterpillarNetwork4` is level-2: each of its biconnected components contains at most two
transfer arcs. -/
example : caterpillarNetwork4.IsLevelTwo := by
  rw [HGTNetwork.isLevelTwo_iff]
  intro B _
  calc (E(B) ∩ {e | caterpillarNetwork4.IsTransfer e}).ncard
      ≤ ({10, 11} : Set (Fin 12)).ncard := Set.ncard_le_ncard (fun e he ↦ he.2) (Set.toFinite _)
    _ = 2 := Set.ncard_pair (by decide)

/-! ### The caterpillar tree on four taxa -/

/-- Tails of the arcs of `caterpillarTree4`. The vertices are the root `0`, the parent `1` of
`x₃`, the parent `2` of the cherry and the leaves `3, 4, 5, 6`. -/
def ctrSrc : Fin 6 → Fin 7 := ![0, 0, 1, 1, 2, 2]

/-- Heads of the arcs of `caterpillarTree4`. -/
def ctrTgt : Fin 6 → Fin 7 := ![1, 6, 2, 5, 3, 4]

/-- The parent of each vertex of `caterpillarTree4`; the root is its own. -/
def ctrParent : Fin 7 → Fin 7 := ![0, 0, 1, 2, 2, 1, 0]

/-- The caterpillar tree on four taxa. -/
def caterpillarTree4 : HGTNetwork (Fin 4) (Fin 7) (Fin 6) where
  src := ctrSrc
  tgt := ctrTgt
  root := 0
  leaf := ![3, 4, 5, 6]
  leaf_injective := by decide
  mem_range_leaf := by
    simp only [Nat.card_eq_fintype_card, Set.mem_range]
    decide
  indeg_root := by
    simp only [Nat.card_eq_fintype_card]
    decide
  outdeg_root := by
    simp only [Nat.card_eq_fintype_card]
    decide
  degree_cases := by
    simp only [Nat.card_eq_fintype_card]
    decide
  acyclic := DomainsTest.Biology.Phylogenetics.TreeOfBlobs.acyclic_of_lt ctrSrc ctrTgt (by decide)
  IsTransfer _ := False
  card_tgt_of_isTransfer _ h := h.elim
  existsUnique_isTransfer := by
    simp only [Nat.card_eq_fintype_card]
    intro v hv
    exfalso
    revert v
    decide
  exists_tree_arc := by
    simp only [Set.mem_range, not_false_eq_true, and_true]
    decide
  exists_time := ⟨![0, 1, 2, 3, 3, 2, 1], fun e ↦ ⟨fun h ↦ h.elim, fun _ ↦ by
    fin_cases e <;> norm_num [ctrSrc, ctrTgt]⟩⟩

theorem ctr_src : caterpillarTree4.src = ctrSrc := rfl

theorem ctr_tgt : caterpillarTree4.tgt = ctrTgt := rfl

theorem ctr_leaf : caterpillarTree4.leaf = ![3, 4, 5, 6] := rfl

/-- `a` is `v` or one of its ancestors in `caterpillarTree4`, found within three steps up. -/
def ctrAnc (a v : Fin 7) : Bool :=
  (List.range 4).any fun k ↦ ctrParent^[k] v == a

/-- Descent along the arcs of `caterpillarTree4` is the ancestor relation of `ctrParent`. -/
theorem ctr_descends_iff (a v : Fin 7) :
    caterpillarTree4.Descends Set.univ a v ↔ ctrAnc a v = true := by
  rw [HGTNetwork.descends_iff]
  constructor
  · intro h
    induction h with
    | refl => revert a; decide
    | tail hab hstep ih =>
      obtain ⟨e, -, rfl, rfl⟩ := hstep
      clear hab
      rw [ctr_src] at ih
      rw [ctr_tgt]
      revert ih
      revert e a
      decide
  · intro h
    obtain ⟨k, -, hk⟩ := List.any_eq_true.1 h
    rw [beq_iff_eq] at hk
    clear h
    have hstep : ∀ v : Fin 7, v = 0 ∨ ∃ e, ctrSrc e = ctrParent v ∧ ctrTgt e = v := by
      decide
    induction k generalizing v with
    | zero => exact hk ▸ Relation.ReflTransGen.refl
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      rcases hstep v with rfl | ⟨e, hs, ht⟩
      · exact ih 0 hk
      · exact (ih _ hk).tail ⟨e, Set.mem_univ e, hs, ht⟩

/-- The clusters of `caterpillarTree4`. -/
theorem ctr_cluster_eq (v : Fin 7) :
    caterpillarTree4.cluster Set.univ v = {x | ctrAnc v (![3, 4, 5, 6] x) = true} := by
  ext x
  rw [HGTNetwork.mem_cluster, ctr_descends_iff, ctr_leaf]
  rfl

/-- The clusters of `caterpillarTree4` are the singletons and the sets `{x₁, …, xₖ}` for
`2 ≤ k ≤ 4`. -/
theorem ctr_clusters : caterpillarTree4.clusters Set.univ =
    {C | (∃ k : ℕ, 1 ≤ k ∧ k < 4 ∧ C = {x | x.val ≤ k}) ∨ ∃ i, C = {i}} := by
  ext C
  simp only [HGTNetwork.mem_clusters, ctr_cluster_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, v, rfl⟩
    fin_cases v
    · exact Or.inl ⟨3, by decide, by decide, by ext x; fin_cases x <;> decide⟩
    · exact Or.inl ⟨2, by decide, by decide, by ext x; fin_cases x <;> decide⟩
    · exact Or.inl ⟨1, by decide, by decide, by ext x; fin_cases x <;> decide⟩
    · exact Or.inr ⟨0, by ext x; fin_cases x <;> decide⟩
    · exact Or.inr ⟨1, by ext x; fin_cases x <;> decide⟩
    · exact Or.inr ⟨2, by ext x; fin_cases x <;> decide⟩
    · exact Or.inr ⟨3, by ext x; fin_cases x <;> decide⟩
  · rintro (⟨k, hk1, hk2, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨⟨0, Nat.zero_le _⟩, ?_⟩
      obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      · exact ⟨2, by ext x; fin_cases x <;> decide⟩
      · exact ⟨1, by ext x; fin_cases x <;> decide⟩
      · exact ⟨0, by ext x; fin_cases x <;> decide⟩
    · refine ⟨⟨i, rfl⟩, ?_⟩
      fin_cases i
      · exact ⟨3, by ext x; fin_cases x <;> decide⟩
      · exact ⟨4, by ext x; fin_cases x <;> decide⟩
      · exact ⟨5, by ext x; fin_cases x <;> decide⟩
      · exact ⟨6, by ext x; fin_cases x <;> decide⟩

/-- `caterpillarNetwork4` displays `caterpillarTree4`. -/
example : caterpillarNetwork4.Displays caterpillarTree4 :=
  ⟨fun _ h ↦ h, caterpillarNetwork4.treeArcs, caterpillarNetwork4.isChoice_treeArcs,
    isCaterpillarNetwork_caterpillarNetwork4.2.1.trans ctr_clusters.symm⟩

/-! ### The tree on two taxa -/

/-- The tree on two taxa: a root `0` with two leaves `1` and `2`, arc `i` running from the root to
the leaf `i + 1`. -/
def cherryTree : HGTNetwork (Fin 2) (Fin 3) (Fin 2) where
  src _ := 0
  tgt i := i.succ
  root := 0
  leaf := ![1, 2]
  leaf_injective := by decide
  mem_range_leaf := by
    simp only [Nat.card_eq_fintype_card, Set.mem_range]
    decide
  indeg_root := by
    simp only [Nat.card_eq_fintype_card]
    decide
  outdeg_root := by
    simp only [Nat.card_eq_fintype_card]
    decide
  degree_cases := by
    simp only [Nat.card_eq_fintype_card]
    decide
  acyclic := DomainsTest.Biology.Phylogenetics.TreeOfBlobs.acyclic_of_lt (fun _ ↦ (0 : Fin 3))
    Fin.succ (by decide)
  IsTransfer _ := False
  card_tgt_of_isTransfer _ h := h.elim
  existsUnique_isTransfer := by
    simp only [Nat.card_eq_fintype_card]
    intro v hv
    exfalso
    revert v
    decide
  exists_tree_arc := by
    simp only [Set.mem_range, not_false_eq_true, and_true]
    decide
  exists_time := ⟨![0, 1, 1], fun e ↦ ⟨fun h ↦ h.elim, fun _ ↦ by
    fin_cases e <;> norm_num⟩⟩

theorem cherryTree_isTree : cherryTree.IsTree := fun _ h ↦ h

/-- `cherryTree` displays itself and is metrizable on itself. -/
example : cherryTree.Displays cherryTree ∧ cherryTree.IsMetrizableOn cherryTree :=
  ⟨cherryTree_isTree.displays_self, cherryTree_isTree.isMetrizableOn_self⟩

/-- `cherryTree` is tree-metrizable. -/
example : cherryTree.IsTreeMetrizable :=
  ⟨Fin 3, Fin 2, inferInstance, inferInstance, cherryTree, cherryTree_isTree.isMetrizableOn_self⟩

end DomainsTest.Biology.Phylogenetics.TreeMetrizableHGTNetworks
