/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.MutationPairwise
public import Domains.Biology.PopulationGenetics.RankedGeneTreeRankingsEquivLabeledHistories
import MathlibExt.Combinatorics.Poset.LinearExtensionHassePath
import Mathlib.Data.List.GetD

/-!
# The mergers of a ranked history as nodes of its tree

A ranked history of `n` sampled genes gives, for each step, the positions of the two merging
lineages in the current list of lineages. This file names the nodes of the binary tree that the
history builds: node `x < n` is the leaf of the sampled gene `x`, and node `n + i` is the lineage
made by the merger of step `i < n - 1`.

## Main definitions

* `lineageNames h t`: the nodes that are lineages after `t` mergers, in the order of the list of
  lineages.
* `fstChild h i` and `sndChild h i`: the children of node `n + i`.
* `nodeCluster h x`: the sampled genes below node `x`.
* `IsChildClosed h J`: the set `J` of mergers contains, with a merger, those of its children that
  are mergers.

## Main results

* `nodeCluster_merger` and `disjoint_nodeCluster_children`: the cluster of a merger is the disjoint
  union of the clusters of its children.
* `mem_topology_iff_exists_node`: the clades of the history are the clusters of its nodes.
* `card_le_mul_card_rankings`: for `n ≥ 2` there are at most `n * R` child-closed sets of mergers,
  where `R` is the number of ranked histories with the same clades.

## Conventions

Steps are numbered from `0` to `n - 2`, from the present to the past. For `i ≥ n - 1` the values of
`mergeLo`, `mergeHi`, `fstChild` and `sndChild` at `i` and of `nodeCluster` at `n + i` have no
meaning, and neither has `lineageNames h t` for `t ≥ n`.
-/

@[expose] public section

open Finset
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent

namespace Domains.Biology.PopulationGenetics.RankedGeneTree

variable {n : ℕ}

/-! ### Names of the lineages -/

-- Lower position of a merging pair. The smaller of the two positions, in the list of lineages, of
-- the pair that merges at step `i` of the ranked history `h`, and `0` if `i ≥ n - 1`.
def mergeLo (h : RankedHistory n) (i : ℕ) : ℕ :=
  if hi : i < n - 1 then pairLo (h ⟨i, hi⟩) else 0

-- Upper position of a merging pair. The larger of the two positions, in the list of lineages, of
-- the pair that merges at step `i` of the ranked history `h`, and `0` if `i ≥ n - 1`.
def mergeHi (h : RankedHistory n) (i : ℕ) : ℕ :=
  if hi : i < n - 1 then pairHi (h ⟨i, hi⟩) else 0

-- Names of the lineages. The nodes that are lineages after `t` mergers of the ranked history `h`,
-- in the order of the list of lineages: at first the leaves `0, …, n - 1`; the merger of step `t`
-- writes its node `n + t` at the lower of the two merging positions and deletes the upper one.
def lineageNames (h : RankedHistory n) : ℕ → List ℕ
  | 0 => List.range n
  | t + 1 => ((lineageNames h t).set (mergeLo h t) (n + t)).eraseIdx (mergeHi h t)

-- First child of a merger. The node at the lower of the two positions that merge at step `i` of the
-- ranked history `h`.
def fstChild (h : RankedHistory n) (i : ℕ) : ℕ := (lineageNames h i).getD (mergeLo h i) 0

-- Second child of a merger. The node at the upper of the two positions that merge at step `i` of
-- the ranked history `h`.
def sndChild (h : RankedHistory n) (i : ℕ) : ℕ := (lineageNames h i).getD (mergeHi h i) 0

variable (h : RankedHistory n)

-- The two positions merging at step `i < n - 1` are different positions of the list of the `n - i`
-- current lineages.
theorem mergeLo_lt_mergeHi {i : ℕ} (hin : i < n - 1) :
    mergeLo h i < mergeHi h i ∧ mergeHi h i < n - i := by
  simp only [mergeLo, mergeHi, hin, dite_true]
  exact pairLo_lt_pairHi (h ⟨i, hin⟩)

-- After `t ≤ n - 1` mergers there are `n - t` lineages.
theorem length_lineageNames {t : ℕ} (ht : t ≤ n - 1) : (lineageNames h t).length = n - t := by
  induction t with
  | zero => simp [lineageNames]
  | succ t ih =>
    have := mergeLo_lt_mergeHi h (show t < n - 1 by omega)
    have := ih (by omega)
    rw [lineageNames, List.length_eraseIdx_of_lt (by rw [List.length_set]; omega), List.length_set]
    omega

private theorem lt_of_mem_lineageNames {t x : ℕ} (hx : x ∈ lineageNames h t) : x < n + t := by
  induction t generalizing x with
  | zero => simpa [lineageNames] using hx
  | succ t ih =>
    rcases List.mem_or_eq_of_mem_set (List.mem_of_mem_eraseIdx hx) with h' | h'
    · have := ih h'; omega
    · omega

-- Lists that evolve like the names of the lineages. Let `L 0, L 1, …` be lists and `val x` a value
-- for each node `x` of the ranked history `h`, such that `L 0` lists the values of the leaves
-- `0, …, n - 1` and, for each step `t < n - 1` at which `L t` lists the values of the lineages,
-- `L (t + 1)` arises from `L t` by writing the value of node `n + t` at the lower merging position
-- and deleting the upper one. Then, for `t ≤ n - 1`, `L t` lists the values of the lineages after
-- `t` mergers.
theorem eq_map_lineageNames {α : Type*} (L : ℕ → List α) (val : ℕ → α)
    (h0 : L 0 = (List.range n).map val)
    (hs : ∀ t < n - 1, L t = (lineageNames h t).map val →
      L (t + 1) = ((L t).set (mergeLo h t) (val (n + t))).eraseIdx (mergeHi h t)) {t : ℕ}
    (ht : t ≤ n - 1) : L t = (lineageNames h t).map val := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    have ih := ih (by omega)
    rw [hs t (by omega) ih, ih, lineageNames, ← List.map_set, List.eraseIdx_map]

private theorem node_mem_lineageNames {i : ℕ} (hin : i < n - 1) :
    n + i ∈ lineageNames h (i + 1) := by
  obtain ⟨h1, h2⟩ := mergeLo_lt_mergeHi h hin
  have hlen := length_lineageNames h hin.le
  rw [lineageNames, List.mem_eraseIdx_iff_getElem]
  exact ⟨mergeLo h i, by rw [List.length_set]; omega, h1.ne, by simp⟩

-- For `n ≥ 2` the only lineage after all `n - 1` mergers is the last node, `n + (n - 2)`.
theorem lineageNames_last (hn : 2 ≤ n) : lineageNames h (n - 1) = [n + (n - 2)] := by
  have hlen := length_lineageNames h le_rfl
  have hmem := node_mem_lineageNames h (show n - 2 < n - 1 by omega)
  rw [show n - 2 + 1 = n - 1 by omega] at hmem
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 (hlen.trans (by omega))
  rw [hx] at hmem ⊢
  rw [List.mem_singleton.1 hmem]

private theorem getD_mem_lineageNames {i j : ℕ} (hin : i < n - 1) (hj : j < n - i) :
    (lineageNames h i).getD j 0 ∈ lineageNames h i := by
  rw [List.getD_eq_getElem _ _ (by rw [length_lineageNames h hin.le]; exact hj)]
  exact List.getElem_mem _

-- The first child of the node `n + i`, for `i < n - 1`, is an earlier node.
theorem fstChild_lt {i : ℕ} (hin : i < n - 1) : fstChild h i < n + i :=
  lt_of_mem_lineageNames h (getD_mem_lineageNames h hin (by
    have := mergeLo_lt_mergeHi h hin; omega))

-- The second child of the node `n + i`, for `i < n - 1`, is an earlier node.
theorem sndChild_lt {i : ℕ} (hin : i < n - 1) : sndChild h i < n + i :=
  lt_of_mem_lineageNames h (getD_mem_lineageNames h hin (mergeLo_lt_mergeHi h hin).2)

/-! ### Clusters of the nodes -/

/-- **Cluster of a node.** The set of sampled genes below the node `x` of the tree of the ranked
history `h` of `n` genes: the gene `x` alone for a leaf `x < n`, and, for `i < n - 1`, the union of
the two blocks that merge at step `i` for the node `x = n + i`, the lineage made by this merger. For
`x ≥ 2 n - 1`, which is no node, the value has no meaning. -/
def nodeCluster (x : ℕ) : Finset (Fin n) :=
  if hx : x < n then {⟨x, hx⟩} else
    (blocksAfter h (x - n)).getD (mergeLo h (x - n)) ∅ ∪
      (blocksAfter h (x - n)).getD (mergeHi h (x - n)) ∅

-- After `t ≤ n - 1` mergers the ancestral blocks are the clusters of the current lineages, in the
-- same order.
private theorem blocksAfter_eq_map_nodeCluster {t : ℕ} (ht : t ≤ n - 1) :
    blocksAfter h t = (lineageNames h t).map (nodeCluster h) := by
  refine eq_map_lineageNames h (blocksAfter h) (nodeCluster h) ?_ (fun t ht _ => ?_) ht
  · refine List.ext_getElem (by simp [blocksAfter]) fun i h1 h2 => ?_
    simp only [List.length_map, List.length_range] at h2
    simp [blocksAfter, nodeCluster, h2]
  · have e1 : pairLo (h ⟨t, ht⟩) = mergeLo h t := by simp [mergeLo, ht]
    have e2 : pairHi (h ⟨t, ht⟩) = mergeHi h t := by simp [mergeHi, ht]
    rw [blocksAfter_succ h ht, mergeBlocks, e1, e2]
    simp only [nodeCluster, show ¬ n + t < n by omega, dite_false, Nat.add_sub_cancel_left]

-- The cluster of a leaf `x < n` is the sampled gene `x` alone.
theorem nodeCluster_leaf {x : ℕ} (hx : x < n) : nodeCluster h x = {⟨x, hx⟩} := by
  simp [nodeCluster, hx]

private theorem blocksAfter_getD {i j : ℕ} (hin : i < n - 1) (hj : j < n - i) :
    (blocksAfter h i).getD j ∅ = nodeCluster h ((lineageNames h i).getD j 0) := by
  have hj' : j < (lineageNames h i).length := by rw [length_lineageNames h hin.le]; exact hj
  rw [blocksAfter_eq_map_nodeCluster h hin.le, List.getD_eq_getElem _ _ hj',
    List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map]

-- Cluster of a merger. For `i < n - 1` the cluster of the node `n + i` is the union of the clusters
-- of its two children.
theorem nodeCluster_merger {i : ℕ} (hin : i < n - 1) :
    nodeCluster h (n + i) = nodeCluster h (fstChild h i) ∪ nodeCluster h (sndChild h i) := by
  obtain ⟨h1, h2⟩ := mergeLo_lt_mergeHi h hin
  conv_lhs => rw [nodeCluster]
  simp only [show ¬ n + i < n by omega, dite_false, Nat.add_sub_cancel_left]
  rw [blocksAfter_getD h hin (h1.trans h2), blocksAfter_getD h hin h2, fstChild, sndChild]

-- For `i < n - 1` the clusters of the two children of the node `n + i` are disjoint.
theorem disjoint_nodeCluster_children {i : ℕ} (hin : i < n - 1) :
    Disjoint (nodeCluster h (fstChild h i)) (nodeCluster h (sndChild h i)) := by
  obtain ⟨h1, h2⟩ := mergeLo_lt_mergeHi h hin
  obtain ⟨hlen, pos, hpos⟩ := blocksAfter_spec h hin.le
  have hlo : mergeLo h i < (blocksAfter h i).length := by omega
  have hhi : mergeHi h i < (blocksAfter h i).length := by omega
  rw [fstChild, sndChild, ← blocksAfter_getD h hin (h1.trans h2), ← blocksAfter_getD h hin h2,
    List.getD_eq_getElem _ _ hlo, List.getD_eq_getElem _ _ hhi]
  exact disjoint_left.2 fun a ha hb => h1.ne
    ((((hpos a).2 _ hlo).1 ha).trans (((hpos a).2 _ hhi).1 hb).symm)

-- The cluster of each of the `2 n - 1` nodes is nonempty.
theorem nodeCluster_nonempty {x : ℕ} (hxn : x < 2 * n - 1) : (nodeCluster h x).Nonempty := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases hx' : x < n
    · rw [nodeCluster_leaf h hx']; exact singleton_nonempty _
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hx')
      have hin : i < n - 1 := by omega
      rw [nodeCluster_merger h hin]
      have := fstChild_lt h hin
      exact (ih _ this (by omega)).mono subset_union_left

-- The cluster of a merger has at least two elements.
theorem one_lt_card_nodeCluster {c : ℕ} (hc : c < n - 1) : 1 < #(nodeCluster h (n + c)) := by
  have h1 := fstChild_lt h hc
  have h2 := sndChild_lt h hc
  rw [nodeCluster_merger h hc, card_union_of_disjoint (disjoint_nodeCluster_children h hc)]
  have := (nodeCluster_nonempty h (x := fstChild h c) (by omega)).card_pos
  have := (nodeCluster_nonempty h (x := sndChild h c) (by omega)).card_pos
  omega

variable {h} in
-- Clades are clusters of nodes. A set of sampled genes is a clade of the ranked history `h` if and
-- only if it is the cluster of one of its `2 n - 1` nodes.
theorem mem_topology_iff_exists_node {B : Finset (Fin n)} :
    B ∈ topology h ↔ ∃ x < 2 * n - 1, nodeCluster h x = B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [topology, partitionsOf, blocksOf]
  rw [topology_eq_cladesAlong]
  simp only [cladesAlong, mem_biUnion, mem_range, mergeAlong_singletons, List.mem_toFinset]
  constructor
  · rintro ⟨t, ht, hB⟩
    rw [blocksAfter_eq_map_nodeCluster h (by omega)] at hB
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hB
    exact ⟨x, by have := lt_of_mem_lineageNames h hx; omega, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    by_cases hx' : x < n
    · refine ⟨0, by omega, ?_⟩
      rw [blocksAfter_eq_map_nodeCluster h (Nat.zero_le _)]
      exact List.mem_map_of_mem (by simpa [lineageNames] using hx')
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hx')
      have hin : i < n - 1 := by omega
      refine ⟨i + 1, by omega, ?_⟩
      rw [blocksAfter_eq_map_nodeCluster h (by omega)]
      exact List.mem_map_of_mem (node_mem_lineageNames h hin)

-- For `n ≥ 2` the cluster of the last node, `n + (n - 2)`, is the whole sample.
theorem nodeCluster_root (hn : 2 ≤ n) : nodeCluster h (n + (n - 2)) = univ := by
  have h1 := partitionsOf_getD_pred h (by omega)
  rw [partitionsOf_getD h (by omega), blocksAfter_eq_map_nodeCluster h le_rfl,
    lineageNames_last h hn] at h1
  simpa using h1

-- Different nodes have different clusters. For `n ≥ 1` the cluster map is injective on the
-- `2 n - 1` nodes of the ranked history `h`.
private theorem nodeCluster_injOn (hn : 0 < n) :
    Set.InjOn (nodeCluster h) (range (2 * n - 1) : Finset ℕ) := by
  have himg : (range (2 * n - 1)).image (nodeCluster h) = topology h := by
    ext B
    simp only [mem_image, mem_range, mem_topology_iff_exists_node]
  have hcard := Cslib.Bioinformatics.Phylogenetics.Splits.IsBinaryHierarchy.card_add_one
    (topology_isBinaryHierarchy h hn)
  rw [card_univ, Fintype.card_fin] at hcard
  refine card_image_iff.1 ?_
  rw [himg, card_range]
  omega

variable {h}

-- Two mergers with the same cluster are equal.
theorem eq_of_nodeCluster_merger_eq {c d : ℕ} (hc : c < n - 1) (hd : d < n - 1)
    (e : nodeCluster h (n + c) = nodeCluster h (n + d)) : c = d := by
  have := nodeCluster_injOn h (by omega) (mem_coe.2 (mem_range.2 (by omega : n + c < 2 * n - 1)))
    (mem_coe.2 (mem_range.2 (by omega : n + d < 2 * n - 1))) e
  omega

-- Two clades of a ranked history are nested or disjoint.
theorem nested_of_mem_topology {B D : Finset (Fin n)} (hB : B ∈ topology h)
    (hD : D ∈ topology h) : B ⊆ D ∨ D ⊆ B ∨ Disjoint B D := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [topology, partitionsOf, blocksOf] at hB
  exact (topology_isBinaryHierarchy h hn).2.2.2.1 B hB D hD

/-! ### Child-closed sets of mergers -/

/-- **Child-closed set of mergers.** In the tree of the ranked history `h` of `n` sampled genes, the
nodes `0, …, n - 1` are the genes and the node `n + c` is the lineage made by the merger of step
`c`, whose children are the two lineages that merge at this step. A set `J` of steps is child-closed
if, for every `c ∈ J`, each child of the node `n + c` that is itself a merger, that is a node
`n + d`, has its step `d` in `J`. -/
def IsChildClosed (h : RankedHistory n) (J : Finset ℕ) : Prop :=
  ∀ c ∈ J, (n ≤ fstChild h c → fstChild h c - n ∈ J) ∧ (n ≤ sndChild h c → sndChild h c - n ∈ J)

variable {J : Finset ℕ}

-- A merger below another one is below, or equal to, one of its children.
private theorem exists_child_of_subset {a b : ℕ} (ha : a < n - 1) (hb : b < n - 1)
    (hab : nodeCluster h (n + b) ⊆ nodeCluster h (n + a)) (hne : b ≠ a) :
    ∃ x, (x = fstChild h a ∨ x = sndChild h a) ∧ n ≤ x ∧
      nodeCluster h (n + b) ⊆ nodeCluster h x := by
  have hA := fstChild_lt h ha
  have hB := sndChild_lt h ha
  have hbt : nodeCluster h (n + b) ∈ topology h :=
    mem_topology_iff_exists_node.2 ⟨_, by omega, rfl⟩
  have hPt : nodeCluster h (fstChild h a) ∈ topology h :=
    mem_topology_iff_exists_node.2 ⟨_, by omega, rfl⟩
  have hQt : nodeCluster h (sndChild h a) ∈ topology h :=
    mem_topology_iff_exists_node.2 ⟨_, by omega, rfl⟩
  have hle : ∀ x, nodeCluster h (n + b) ⊆ nodeCluster h x → n ≤ x := fun x hx => by
    by_contra hx'
    have h1 := card_le_card hx
    rw [nodeCluster_leaf h (not_le.1 hx'), card_singleton] at h1
    have := one_lt_card_nodeCluster h hb
    omega
  rw [nodeCluster_merger h ha] at hab
  have side : ∀ {P Q : Finset (Fin n)}, nodeCluster h (n + b) ⊆ P ∪ Q →
      Disjoint (nodeCluster h (n + b)) P → nodeCluster h (n + b) ⊆ Q := fun hs hdis x hx =>
    (mem_union.1 (hs hx)).resolve_left (disjoint_left.1 hdis hx)
  suffices nodeCluster h (n + b) ⊆ nodeCluster h (fstChild h a) ∨
      nodeCluster h (n + b) ⊆ nodeCluster h (sndChild h a) by
    rcases this with h | h
    · exact ⟨_, .inl rfl, hle _ h, h⟩
    · exact ⟨_, .inr rfl, hle _ h, h⟩
  rcases nested_of_mem_topology hbt hPt with h' | h' | h'
  · exact .inl h'
  · rcases nested_of_mem_topology hbt hQt with h'' | h'' | h''
    · exact .inr h''
    · refine absurd (eq_of_nodeCluster_merger_eq (h := h) hb ha ?_) hne
      rw [nodeCluster_merger h ha]
      exact Subset.antisymm hab (union_subset h' h'')
    · exact .inl (side (by rwa [union_comm]) h'')
  · exact .inr (side hab h')

-- A child-closed set contains all mergers below its members. Let `J` be a child-closed set of steps
-- `c < n - 1`, let `a ∈ J` and let `b < n - 1` be a step such that the cluster of the node `n + b`
-- is contained in that of `n + a`. Then `b ∈ J`.
private theorem IsChildClosed.mem_of_subset (hcl : IsChildClosed h J) (hJ : J ⊆ range (n - 1))
    {b : ℕ} (hb : b < n - 1) :
    ∀ {a}, a ∈ J → nodeCluster h (n + b) ⊆ nodeCluster h (n + a) → b ∈ J := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha hab
    have ha' := mem_range.1 (hJ ha)
    have hA := fstChild_lt h ha'
    have hB := sndChild_lt h ha'
    by_cases hne : b = a
    · exact hne ▸ ha
    obtain ⟨x, hx, hxn, hsub⟩ := exists_child_of_subset ha' hb hab hne
    refine ih (x - n) (by omega) ?_ (by rwa [Nat.add_sub_of_le hxn])
    rcases hx with rfl | rfl
    · exact (hcl a ha).1 hxn
    · exact (hcl a ha).2 hxn

-- A merger whose cluster is contained in that of another one is not later.
private theorem le_of_nodeCluster_merger_subset {a b : ℕ} (ha : a < n - 1) (hb : b < n - 1)
    (hab : nodeCluster h (n + b) ⊆ nodeCluster h (n + a)) : b ≤ a := by
  have hcl : IsChildClosed h (range (a + 1)) := fun c hc => by
    have hc' := mem_range.1 hc
    have hA := fstChild_lt h (show c < n - 1 by omega)
    have hB := sndChild_lt h (show c < n - 1 by omega)
    exact ⟨fun _ => mem_range.2 (by omega), fun _ => mem_range.2 (by omega)⟩
  exact Nat.lt_succ_iff.1 (mem_range.1 (hcl.mem_of_subset
    (range_subset_range.2 (by omega)) hb (self_mem_range_succ a) hab))

section Counting

open Coalescent.MultifurcatingHistories

-- The internal clade of a merger.
private def mergerClade (h : RankedHistory n) (c : Fin (n - 1)) : internalNodes (topology h) :=
  ⟨nodeCluster h (n + c), mem_internalNodes.2
    ⟨mem_topology_iff_exists_node.2 ⟨_, by omega, rfl⟩, one_lt_card_nodeCluster h c.2⟩⟩

private theorem mergerClade_bijective (h : RankedHistory n) :
    Function.Bijective (mergerClade h) := by
  refine ⟨fun c c' e => Fin.ext (eq_of_nodeCluster_merger_eq c.2 c'.2 (congrArg Subtype.val e)),
    fun ⟨B, hB⟩ => ?_⟩
  obtain ⟨hB, h1⟩ := mem_internalNodes.1 hB
  obtain ⟨x, hx, rfl⟩ := mem_topology_iff_exists_node.1 hB
  have hxn : n ≤ x := by
    by_contra h'
    rw [nodeCluster_leaf h (not_le.1 h'), card_singleton] at h1
    exact lt_irrefl _ h1
  exact ⟨⟨x - n, by omega⟩, Subtype.ext (by simp only [mergerClade, Nat.add_sub_of_le hxn])⟩

-- The mergers of `J`, then the others, each part in the order of the history.
private def firstList (h : RankedHistory n) (J : Finset ℕ) : List (internalNodes (topology h)) :=
  ((List.finRange (n - 1)).filter (fun c : Fin (n - 1) => (c : ℕ) ∈ J) ++
    (List.finRange (n - 1)).filter fun c : Fin (n - 1) => ¬ (c : ℕ) ∈ J).map (mergerClade h)

private theorem firstList_mem (hJ : J ⊆ range (n - 1)) (hcl : IsChildClosed h J) :
    firstList h J ∈ linearExtensionLists (internalNodes (topology h)) := by
  have hnd := List.nodup_finRange (n - 1)
  have hle : ∀ a b : Fin (n - 1), mergerClade h b < mergerClade h a → b < a := fun a b hba => by
    have h' : nodeCluster h (n + b) ⊂ nodeCluster h (n + a) := hba
    refine lt_of_le_of_ne (le_of_nodeCluster_merger_subset a.2 b.2 h'.subset) fun e => ?_
    rw [e] at h'
    exact ssubset_irrefl _ h'
  refine ⟨List.Nodup.map (mergerClade_bijective h).1
    (List.nodup_append.2 ⟨hnd.filter _, hnd.filter _, ?_⟩), fun x => ?_, ?_⟩
  · intro a ha b hb e
    subst e
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact hb.2 ha.2
  · obtain ⟨c, rfl⟩ := (mergerClade_bijective h).2 x
    refine List.mem_map_of_mem (List.mem_append.2 ?_)
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact em _
  · refine List.pairwise_map.2 (List.pairwise_append.2 ⟨?_, ?_, fun a ha b hb hba => ?_⟩)
    · exact ((List.pairwise_lt_finRange _).filter _).imp fun hab h' => lt_asymm hab (hle _ _ h')
    · exact ((List.pairwise_lt_finRange _).filter _).imp fun hab h' => lt_asymm hab (hle _ _ h')
    · simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha hb
      have h' : nodeCluster h (n + b) ⊂ nodeCluster h (n + a) := hba
      exact hb (hcl.mem_of_subset hJ b.2 ha h'.subset)

private theorem mem_take_firstList (hJ : J ⊆ range (n - 1)) (c : Fin (n - 1)) :
    mergerClade h c ∈ (firstList h J).take #J ↔ (c : ℕ) ∈ J := by
  have hlen : ((List.finRange (n - 1)).filter fun c : Fin (n - 1) => (c : ℕ) ∈ J).length = #J := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
      ← card_map Fin.valEmbedding]
    congr 1
    ext c
    simp only [mem_map, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, Fin.valEmbedding_apply]
    exact ⟨by rintro ⟨d, hd, rfl⟩; exact hd, fun h' => ⟨⟨c, mem_range.1 (hJ h')⟩, h', rfl⟩⟩
  rw [firstList, List.map_append, List.take_left' (by rw [List.length_map, hlen]),
    List.mem_map_of_injective (mergerClade_bijective h).1]
  simp

/-- **Child-closed sets of mergers are few.** Let `h` be a ranked history of `n ≥ 2` sampled genes
and let `R` be the number of ranked histories with the same clades. Every family of child-closed
sets of steps `c < n - 1` of `h`, that is of sets that contain with each merger those of its
children that are mergers, has at most `n * R` members.

Source: derived here. -/
theorem card_le_mul_card_rankings (hn : 2 ≤ n) (F : Finset (Finset ℕ))
    (hF : ∀ J ∈ F, J ⊆ range (n - 1) ∧ IsChildClosed h J) :
    #F ≤ n * #(rankings n (topology h)) := by
  classical
  obtain ⟨e, -⟩ := rankings_equiv_labeledHistories h hn
  let E : linearExtensionLists (internalNodes (topology h)) ≃ rankings n (topology h) :=
    linearExtensionListsEquivLinearExtensions.trans e.symm
  have hprod : #(range n ×ˢ rankings n (topology h)) = n * #(rankings n (topology h)) := by
    rw [card_product, card_range]
  rw [← card_attach, ← hprod]
  refine card_le_card_of_injOn (fun J => (#J.1, (E ⟨firstList h J.1,
    firstList_mem (hF J.1 J.2).1 (hF J.1 J.2).2⟩).1)) (fun J _ => ?_) fun J _ J' _ he => ?_
  · refine mem_coe.2 (mem_product.2 ⟨mem_range.2 ?_, Subtype.property _⟩)
    have := card_le_card (hF J.1 J.2).1
    rw [card_range] at this
    simp only
    omega
  · obtain ⟨h1, h2⟩ := Prod.mk.inj he
    have h3 := congrArg Subtype.val (E.injective (Subtype.ext h2))
    simp only at h3
    refine Subtype.ext (Finset.ext fun c => ?_)
    by_cases hc : c < n - 1
    · rw [← mem_take_firstList (h := h) (hF J.1 J.2).1 ⟨c, hc⟩,
        ← mem_take_firstList (h := h) (hF J'.1 J'.2).1 ⟨c, hc⟩, h3, h1]
    · exact ⟨fun h' => absurd (mem_range.1 ((hF J.1 J.2).1 h')) hc,
        fun h' => absurd (mem_range.1 ((hF J'.1 J'.2).1 h')) hc⟩

end Counting

end Domains.Biology.PopulationGenetics.RankedGeneTree
