/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.MultispeciesCoalescentMergeLaw
public import Domains.Biology.PopulationGenetics.RankedGeneTreeMergers
import Mathlib.Data.List.GetD

/-!
# Unranked gene tree probabilities from a table of clusters

Let `S` be a dated species tree and `G` a ranked gene history, both with `n` leaves. The probability
that the gene tree under `S` has the clades of `G`, in any order of the mergers, is read off a table
with one entry for each node `x` of `S`, each number `s` of mergers and each set `J` of mergers of
`G`: the probability that the clusters formed below `x` and by the first `s` mergers of the
population above `x` are the single genes and the clusters of the mergers in `J`. This file defines
the table and proves the identities that determine its entries from entries for smaller nodes or for
fewer mergers. Entries for sets `J` that are not child-closed are `0`, so that by
`card_le_mul_card_rankings` only few sets matter.

## Main definitions

* `speciesSubtree S hn x`: the part of the species tree below node `x`, with the ages
  `mergerAge S i` of the divergences and `nodeAge S x` of the nodes of `S`.
* `mergerClusters G z J`: the single genes of `z` with the clusters of the mergers in `J`.
* `clusterTable S hn G x s J`: the table.
* `branchTopLaw S hn G x t J`: the same probability at the top of a branch of length `t` above `x`.

## Main results

* `clusterLaw_speciesSubtree`: `branchTopLaw` is the law of the clusters at the top of a branch.
* `clusterTable_merger_zero`, `clusterTable_merger_succ`, `clusterTable_merger_eq_zero`: the entries
  before the first merger, the recursion on the number of mergers, and the entries that vanish.
* `geneTreeProb_eq_sum_clusterTable`: the probability of the clades of `G` is a sum of entries at
  the root of `S`.

## Conventions

The nodes of `S` are the nodes of its history: the leaves `x < n`, and `n + i` for the divergence of
step `i < n - 1`. The parameter `hn : 0 < n` only supplies a leaf for values that have no meaning.
-/

@[expose] public section

open Finset
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.KingmanBlockCounting
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent

namespace Domains.Biology.PopulationGenetics.RankedGeneTree

variable {n : ℕ}

/-! ### Subtrees of a dated species tree -/

-- Age of a divergence. The age of step `i` of the dated species tree `S`, and `0` if `i ≥ n - 1`.
noncomputable def mergerAge (S : DatedTree n) (i : ℕ) : ℝ :=
  if hi : i < n - 1 then S.age ⟨i, hi⟩ else 0

-- Age of a node of the dated species tree `S`: `0` for a leaf `x < n`, and the age of the
-- divergence of step `i` for `x = n + i`.
noncomputable def nodeAge (S : DatedTree n) (x : ℕ) : ℝ := if x < n then 0 else mergerAge S (x - n)

-- Subtree below a node. The part of the dated species tree `S` below its node `x`: a leaf for
-- `x < n`; for `x = n + i` with `i < n - 1`, the subtrees below the two children of `x`, joined at
-- a root whose own branch has length `0`. The root branch of a child that is itself a divergence
-- gets as its length the difference of the ages of `x` and of the child; leaves have no branch
-- length. For `x ≥ 2 n - 1`, which is no node, the value is a leaf.
noncomputable def speciesSubtree (S : DatedTree n) (hn : 0 < n) (x : ℕ) : SpeciesTree n :=
  if hx : x < n then .leaf ⟨x, hx⟩ else if _hi : x - n < n - 1 then
    .node
      (withStem (mergerAge S (x - n) - nodeAge S (fstChild S.history (x - n)))
        (speciesSubtree S hn (fstChild S.history (x - n))))
      (withStem (mergerAge S (x - n) - nodeAge S (sndChild S.history (x - n)))
        (speciesSubtree S hn (sndChild S.history (x - n)))) 0
  else .leaf ⟨0, hn⟩
termination_by x
decreasing_by
  · have := fstChild_lt S.history ‹x - n < n - 1›; omega
  · have := sndChild_lt S.history ‹x - n < n - 1›; omega

variable (S : DatedTree n) (hn : 0 < n)

-- The subtree below a leaf `x < n` of the dated species tree is that leaf.
private theorem speciesSubtree_leaf {x : ℕ} (hx : x < n) :
    speciesSubtree S hn x = .leaf ⟨x, hx⟩ := by
  rw [speciesSubtree, dite_eq_left hx]

-- The subtree below the node `n + i`, for `i < n - 1`, joins the subtrees below its two children,
-- with branch lengths that are differences of ages.
private theorem speciesSubtree_merger {i : ℕ} (hin : i < n - 1) : speciesSubtree S hn (n + i) =
    .node
      (withStem (mergerAge S i - nodeAge S (fstChild S.history i))
        (speciesSubtree S hn (fstChild S.history i)))
      (withStem (mergerAge S i - nodeAge S (sndChild S.history i))
        (speciesSubtree S hn (sndChild S.history i))) 0 := by
  rw [speciesSubtree, dite_eq_right (by omega), dite_eq_left (by omega)]
  simp only [Nat.add_sub_cancel_left]

-- For `n ≥ 2` the species tree of a dated tree is the subtree below its last node.
private theorem toSpeciesTree_eq_speciesSubtree (hn2 : 2 ≤ n) :
    S.toSpeciesTree hn = speciesSubtree S hn (n + (n - 2)) := by
  let d : SpeciesTree n := .leaf ⟨0, hn⟩
  let step : List (SpeciesTree n × ℝ) → Fin (n - 1) → List (SpeciesTree n × ℝ) := fun bs i =>
    let p := (S.history i).1.map Fin.valEmbedding
    let a := p.min.getD 0
    let b := p.max.getD 0
    let x := bs.getD a (d, 0)
    let y := bs.getD b (d, 0)
    let t := S.age i
    let tree := SpeciesTree.node (withStem (t - x.2) x.1) (withStem (t - y.2) y.1) 0
    (bs.set a (tree, t)).eraseIdx b
  let L : ℕ → List (SpeciesTree n × ℝ) := fun t => ((List.finRange (n - 1)).take t).foldl step
    ((List.finRange n).map fun j => (SpeciesTree.leaf j, (0 : ℝ)))
  have key : L (n - 1) = (lineageNames S.history (n - 1)).map fun x =>
      (speciesSubtree S hn x, nodeAge S x) := by
    refine eq_map_lineageNames S.history L _ ?_ (fun t ht hL => ?_) le_rfl
    · refine List.ext_getElem (by simp [L]) fun i h1 h2 => ?_
      simp only [List.length_map, List.length_range] at h2
      simp [L, speciesSubtree_leaf S hn h2, nodeAge, h2]
    · obtain ⟨h1, h2⟩ := mergeLo_lt_mergeHi S.history ht
      have hget : ∀ j < n - t, (L t).getD j (d, 0) =
          (speciesSubtree S hn ((lineageNames S.history t).getD j 0),
            nodeAge S ((lineageNames S.history t).getD j 0)) := fun j hj => by
        have hj' : j < (lineageNames S.history t).length := by
          rw [length_lineageNames S.history ht.le]; exact hj
        rw [hL, List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ (by rwa [List.length_map]),
          List.getElem_map]
      have htake : (List.finRange (n - 1)).take (t + 1) =
          (List.finRange (n - 1)).take t ++ [⟨t, ht⟩] := by
        rw [List.take_succ_eq_append_getElem (by simpa using ht), List.getElem_finRange]
        rfl
      have hstep : L (t + 1) = step (L t) ⟨t, ht⟩ := by
        simp only [L, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have ea : ((S.history ⟨t, ht⟩).1.map Fin.valEmbedding).min.getD 0 = mergeLo S.history t := by
        simp only [mergeLo, pairLo, ht, dite_true]
      have eb : ((S.history ⟨t, ht⟩).1.map Fin.valEmbedding).max.getD 0 = mergeHi S.history t := by
        simp only [mergeHi, pairHi, ht, dite_true]
      have eage : nodeAge S (n + t) = S.age ⟨t, ht⟩ := by simp [nodeAge, mergerAge, ht]
      have eage' : mergerAge S t = S.age ⟨t, ht⟩ := by simp [mergerAge, ht]
      rw [hstep, speciesSubtree_merger S hn ht, eage, eage']
      simp only [step, ea, eb, hget _ (h1.trans h2), hget _ h2]
      rfl
  have h1 : L (n - 1) = (List.finRange (n - 1)).foldl step
      ((List.finRange n).map fun j => (SpeciesTree.leaf j, (0 : ℝ))) := by
    simp only [L]
    rw [List.take_of_length_le (by simp)]
  rw [lineageNames_last _ hn2, h1] at key
  change (((List.finRange (n - 1)).foldl step
    ((List.finRange n).map fun j => (SpeciesTree.leaf j, (0 : ℝ)))).getD 0 (d, 0)).1 = _
  rw [key]
  rfl

private theorem taxa_withStem (t : ℝ) (T : SpeciesTree n) : (withStem t T).taxa = T.taxa := by
  cases T <;> rfl

private theorem distinctLeaves_withStem (t : ℝ) {T : SpeciesTree n} (hT : T.DistinctLeaves) :
    (withStem t T).DistinctLeaves := by
  cases T <;> exact hT

-- The subtree below a node has distinct leaves, and its species are the cluster of the node.
private theorem speciesSubtree_spec {x : ℕ} (hx : x < 2 * n - 1) :
    (speciesSubtree S hn x).taxa = nodeCluster S.history x ∧
      (speciesSubtree S hn x).DistinctLeaves := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases hx' : x < n
    · rw [nodeCluster_leaf _ hx', speciesSubtree_leaf S hn hx']
      exact ⟨rfl, trivial⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hx')
      have hin : i < n - 1 := by omega
      have hA := fstChild_lt S.history hin
      have hB := sndChild_lt S.history hin
      obtain ⟨tA, dA⟩ := ih _ hA (by omega)
      obtain ⟨tB, dB⟩ := ih _ hB (by omega)
      rw [speciesSubtree_merger S hn hin, nodeCluster_merger _ hin]
      refine ⟨?_, distinctLeaves_withStem _ dA, distinctLeaves_withStem _ dB, ?_⟩
      · rw [SpeciesTree.taxa, taxa_withStem, taxa_withStem, tA, tB]
      · rw [taxa_withStem, taxa_withStem, tA, tB]
        exact disjoint_nodeCluster_children _ hin

/-! ### Clusters of a set of mergers -/

-- Clusters of a set of mergers. For a ranked gene history `G`, a set `z` of sampled genes and a set
-- `J` of steps of `G`, the family of the single genes of `z` and of the clusters of the mergers of
-- the steps in `J`.
def mergerClusters (G : RankedHistory n) (z : Finset (Fin n)) (J : Finset ℕ) :
    Finset (Finset (Fin n)) :=
  z.image ({·}) ∪ J.image fun c => nodeCluster G (n + c)

variable {G : RankedHistory n} {z z' : Finset (Fin n)} {J J' : Finset ℕ}

private theorem mem_mergerClusters {B : Finset (Fin n)} :
    B ∈ mergerClusters G z J ↔ (∃ i ∈ z, {i} = B) ∨ ∃ c ∈ J, nodeCluster G (n + c) = B := by
  simp only [mergerClusters, mem_union, mem_image]

private theorem nodeCluster_merger_ne_singleton {c : ℕ} (hc : c < n - 1) (i : Fin n) :
    nodeCluster G (n + c) ≠ {i} := fun e => by
  have := one_lt_card_nodeCluster G hc
  rw [e, card_singleton] at this
  exact lt_irrefl _ this

private theorem eq_of_nodeCluster_eq (hJ : J ⊆ range (n - 1)) (hJ' : J' ⊆ range (n - 1)) {c d : ℕ}
    (hc : c ∈ J) (hd : d ∈ J') (e : nodeCluster G (n + c) = nodeCluster G (n + d)) : c = d :=
  eq_of_nodeCluster_merger_eq (mem_range.1 (hJ hc)) (mem_range.1 (hJ' hd)) e

private theorem card_mergerClusters (hJ : J ⊆ range (n - 1)) :
    #(mergerClusters G z J) = #z + #J := by
  rw [mergerClusters, card_union_of_disjoint, card_image_of_injective _ singleton_injective,
    card_image_of_injOn fun c hc d hd e => eq_of_nodeCluster_eq hJ hJ hc hd e]
  refine disjoint_left.2 fun B hB hB' => ?_
  obtain ⟨i, -, rfl⟩ := mem_image.1 hB
  obtain ⟨c, hc, e⟩ := mem_image.1 hB'
  exact nodeCluster_merger_ne_singleton (mem_range.1 (hJ hc)) i e

private theorem mergerClusters_subset_topology (hJ : J ⊆ range (n - 1)) :
    mergerClusters G z J ⊆ topology G := by
  intro B hB
  rw [mem_topology_iff_exists_node]
  rcases mem_mergerClusters.1 hB with ⟨i, -, rfl⟩ | ⟨c, hc, rfl⟩
  · exact ⟨i, by omega, nodeCluster_leaf G i.2⟩
  · have := mem_range.1 (hJ hc)
    exact ⟨n + c, by omega, rfl⟩

-- For `n ≥ 1` the clades of a ranked history are the single genes and the clusters of all its
-- mergers.
private theorem mergerClusters_range (hn : 0 < n) :
    mergerClusters G univ (range (n - 1)) = topology G := by
  refine Subset.antisymm (mergerClusters_subset_topology Subset.rfl) fun B hB => ?_
  obtain ⟨x, hx, rfl⟩ := mem_topology_iff_exists_node.1 hB
  rw [mem_mergerClusters]
  by_cases hx' : x < n
  · exact .inl ⟨⟨x, hx'⟩, mem_univ _, (nodeCluster_leaf G hx').symm⟩
  · exact .inr ⟨x - n, mem_range.2 (by omega), by rw [Nat.add_sub_of_le (not_lt.1 hx')]⟩

private theorem child_mem_mergerClusters (hJ : J ⊆ range (n - 1))
    (hz : ∀ c ∈ J, nodeCluster G (n + c) ⊆ z) {c x : ℕ} (hc : c ∈ J)
    (hx : x = fstChild G c ∨ x = sndChild G c) (hcl : n ≤ x → x - n ∈ J) :
    nodeCluster G x ∈ mergerClusters G z J := by
  rw [mem_mergerClusters]
  by_cases hxn : x < n
  · refine .inl ⟨⟨x, hxn⟩, hz c hc ?_, (nodeCluster_leaf G hxn).symm⟩
    have hmem : (⟨x, hxn⟩ : Fin n) ∈ nodeCluster G x := by
      rw [nodeCluster_leaf G hxn]; exact mem_singleton_self _
    rw [nodeCluster_merger G (mem_range.1 (hJ hc))]
    rcases hx with rfl | rfl
    · exact mem_union_left _ hmem
    · exact mem_union_right _ hmem
  · exact .inr ⟨x - n, hcl (not_lt.1 hxn), by rw [Nat.add_sub_of_le (not_lt.1 hxn)]⟩

private theorem isTreeFamily_mergerClusters (hJ : J ⊆ range (n - 1)) (hcl : IsChildClosed G J)
    (hz : ∀ c ∈ J, nodeCluster G (n + c) ⊆ z) : IsTreeFamily (mergerClusters G z J) where
  nonempty B hB := by
    obtain ⟨x, hx, rfl⟩ := mem_topology_iff_exists_node.1 (mergerClusters_subset_topology hJ hB)
    exact nodeCluster_nonempty G hx
  nested B hB D hD := nested_of_mem_topology (mergerClusters_subset_topology hJ hB)
    (mergerClusters_subset_topology hJ hD)
  split B hB hB1 := by
    rcases mem_mergerClusters.1 hB with ⟨i, -, rfl⟩ | ⟨c, hc, rfl⟩
    · simp at hB1
    · have hc' := mem_range.1 (hJ hc)
      exact ⟨_, child_mem_mergerClusters hJ hz hc (.inl rfl) (hcl c hc).1, _,
        child_mem_mergerClusters hJ hz hc (.inr rfl) (hcl c hc).2,
        disjoint_nodeCluster_children G hc', (nodeCluster_merger G hc').symm⟩

private theorem filter_mergerClusters (hz : z' ⊆ z) :
    (mergerClusters G z J).filter (· ⊆ z') =
      mergerClusters G z' (J.filter fun c => nodeCluster G (n + c) ⊆ z') := by
  ext B
  simp only [mem_filter, mem_mergerClusters]
  constructor
  · rintro ⟨⟨i, -, rfl⟩ | ⟨c, hc, rfl⟩, h⟩
    · exact .inl ⟨i, singleton_subset_iff.1 h, rfl⟩
    · exact .inr ⟨c, ⟨hc, h⟩, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨c, ⟨hc, h⟩, rfl⟩)
    · exact ⟨.inl ⟨i, hz hi, rfl⟩, singleton_subset_iff.2 hi⟩
    · exact ⟨.inr ⟨c, hc, rfl⟩, h⟩

private theorem erase_mergerClusters (hJ : J ⊆ range (n - 1)) {c : ℕ} (hc : c ∈ J) :
    (mergerClusters G z J).erase (nodeCluster G (n + c)) = mergerClusters G z (J.erase c) := by
  ext B
  simp only [mem_erase, mem_mergerClusters]
  constructor
  · rintro ⟨hne, ⟨i, hi, rfl⟩ | ⟨d, hd, rfl⟩⟩
    · exact .inl ⟨i, hi, rfl⟩
    · exact .inr ⟨d, ⟨fun e => hne (e ▸ rfl), hd⟩, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨d, ⟨hne, hd⟩, rfl⟩)
    · exact ⟨(nodeCluster_merger_ne_singleton (mem_range.1 (hJ hc)) i).symm, .inl ⟨i, hi, rfl⟩⟩
    · exact ⟨fun e => hne (eq_of_nodeCluster_eq hJ hJ hd hc e), .inr ⟨d, hd, rfl⟩⟩

private theorem sum_mergerClusters (hJ : J ⊆ range (n - 1)) (f : Finset (Fin n) → ℝ) :
    ∑ B ∈ mergerClusters G z J with 1 < #B, f B = ∑ c ∈ J, f (nodeCluster G (n + c)) := by
  have : (mergerClusters G z J).filter (fun B => 1 < #B) =
      J.image fun c => nodeCluster G (n + c) := by
    ext B
    simp only [mem_filter, mem_mergerClusters, mem_image]
    constructor
    · rintro ⟨⟨i, -, rfl⟩ | h, h1⟩
      · simp at h1
      · exact h
    · rintro ⟨c, hc, rfl⟩
      exact ⟨.inr ⟨c, hc, rfl⟩, one_lt_card_nodeCluster G (mem_range.1 (hJ hc))⟩
  rw [this, sum_image fun c hc d hd e => eq_of_nodeCluster_eq hJ hJ hc hd e]

private theorem union_mergerClusters : mergerClusters G z J ∪ mergerClusters G z' J' =
    mergerClusters G (z ∪ z') (J ∪ J') := by
  simp only [mergerClusters, image_union]
  exact union_union_union_comm _ _ _ _

variable (z) in
private theorem mem_of_nodeCluster_mem (hJ : J ⊆ range (n - 1)) {c : ℕ} (hc : c < n - 1)
    (h : nodeCluster G (n + c) ∈ mergerClusters G z J) : c ∈ J := by
  rcases mem_mergerClusters.1 h with ⟨i, -, e⟩ | ⟨d, hd, e⟩
  · exact absurd e.symm (nodeCluster_merger_ne_singleton hc i)
  · rwa [← eq_of_nodeCluster_merger_eq (mem_range.1 (hJ hd)) hc e]

private theorem eq_of_subset_of_union_eq {X Y P Q : Finset (Fin n)} (hX : X ∈ topology G)
    (hY : Y ∈ topology G) (hP : P ∈ topology G) (hQ : Q ∈ topology G) (hXY : Disjoint X Y)
    (hPQ : Disjoint P Q) (hu : X ∪ Y = P ∪ Q) (h : P ⊆ X) : P = X := by
  have hne : ∀ {B}, B ∈ topology G → B.Nonempty := fun hB => by
    obtain ⟨x, hx, rfl⟩ := mem_topology_iff_exists_node.1 hB
    exact nodeCluster_nonempty G hx
  by_contra hPX
  obtain ⟨a, haX, haP⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨h, hPX⟩)
  have haQ : a ∈ Q := (mem_union.1 (hu ▸ mem_union_left _ haX)).resolve_left haP
  obtain ⟨y, hy⟩ := hne hY
  obtain ⟨b, hb⟩ := hne hP
  rcases nested_of_mem_topology hQ hX with h' | h' | h'
  · have hyQ : y ∈ Q := (mem_union.1 (hu ▸ mem_union_right _ hy)).resolve_left fun hyP =>
      disjoint_left.1 hXY (h hyP) hy
    exact disjoint_left.1 hXY (h' hyQ) hy
  · exact disjoint_left.1 hPQ hb (h' (h hb))
  · exact disjoint_left.1 h' haQ haX

-- A set is in at most one way the union of two disjoint clades.
private theorem eq_or_eq_of_union_eq {X Y P Q : Finset (Fin n)} (hX : X ∈ topology G)
    (hY : Y ∈ topology G) (hP : P ∈ topology G) (hQ : Q ∈ topology G) (hXY : Disjoint X Y)
    (hPQ : Disjoint P Q) (hu : X ∪ Y = P ∪ Q) : P = X ∨ P = Y := by
  rcases nested_of_mem_topology hP hX with h | h | h
  · exact .inl (eq_of_subset_of_union_eq hX hY hP hQ hXY hPQ hu h)
  · exact .inl (eq_of_subset_of_union_eq hP hQ hX hY hPQ hXY hu.symm h).symm
  · refine .inr (eq_of_subset_of_union_eq hY hX hP hQ hXY.symm hPQ (by rw [union_comm, hu]) ?_)
    exact fun a ha => (mem_union.1 (hu ▸ mem_union_left _ ha)).resolve_left (disjoint_left.1 h ha)

private theorem union_ne_of_child_notMem (hJ : J ⊆ range (n - 1)) {c x : ℕ} (hc : c ∈ J)
    (hx : x = fstChild G c ∨ x = sndChild G c) (hxn : n ≤ x) (hxJ : x - n ∉ J) :
    ∀ X ∈ mergerClusters G z J, ∀ Y ∈ mergerClusters G z J, Disjoint X Y →
      X ∪ Y ≠ nodeCluster G (n + c) := by
  intro X hX Y hY hd hu
  have hc' := mem_range.1 (hJ hc)
  have hA := fstChild_lt G hc'
  have hB := sndChild_lt G hc'
  have hXt := mergerClusters_subset_topology hJ hX
  have hYt := mergerClusters_subset_topology hJ hY
  have hPt : nodeCluster G (fstChild G c) ∈ topology G :=
    mem_topology_iff_exists_node.2 ⟨_, by omega, rfl⟩
  have hQt : nodeCluster G (sndChild G c) ∈ topology G :=
    mem_topology_iff_exists_node.2 ⟨_, by omega, rfl⟩
  have hdk := disjoint_nodeCluster_children G hc'
  rw [nodeCluster_merger G hc'] at hu
  have h1 := eq_or_eq_of_union_eq hXt hYt hPt hQt hd hdk hu
  have h2 := eq_or_eq_of_union_eq hXt hYt hQt hPt hd hdk.symm (by rw [hu, union_comm])
  have hmem : nodeCluster G x ∈ mergerClusters G z J := by
    rcases hx with rfl | rfl
    · rcases h1 with h | h <;> rwa [h]
    · rcases h2 with h | h <;> rwa [h]
  refine hxJ (mem_of_nodeCluster_mem (G := G) z hJ (by omega) ?_)
  rwa [Nat.add_sub_of_le hxn]

/-! ### The table -/

/-- **Table of cluster probabilities.** Let `S` be a dated species tree and `G` a ranked gene
history, both with `n` leaves. For a node `x = n + i` of `S`, with `i < n - 1`, a number `s` and a
set `J` of steps of `G`, this is the probability that more than `s` lineages enter the population
above `x` and that, after `s` mergers there, the clusters formed so far are exactly the single genes
below `x` and the clusters of the mergers of `G` in `J`. For a leaf `x < n`, whose population never
has two lineages, it is `1` if `s = 0` and `J` is empty, and `0` otherwise. For `x ≥ 2 n - 1` the
value has no meaning. -/
noncomputable def clusterTable (S : DatedTree n) (hn : 0 < n) (G : RankedHistory n) (x s : ℕ)
    (J : Finset ℕ) : ℝ :=
  if x < n then (if s = 0 ∧ J = ∅ then 1 else 0) else
    mergeLaw
      (withStem (mergerAge S (x - n) - nodeAge S (fstChild S.history (x - n)))
        (speciesSubtree S hn (fstChild S.history (x - n))))
      (withStem (mergerAge S (x - n) - nodeAge S (sndChild S.history (x - n)))
        (speciesSubtree S hn (sndChild S.history (x - n)))) s
      (mergerClusters G (nodeCluster S.history x) J)

/-- **Cluster probabilities at the top of a branch.** Let `z` be the cluster of the node `x` of the
dated species tree `S` with `n` leaves, let `J` be a set of steps of the ranked gene history `G` and
`m = |z| - |J|` (`0` if `|J| ≥ |z|`). This is the sum over `s < n` of `tavareProb (m + s) m t`,
Tavaré's formula for the probability that `m + s` lineages have `m` ancestors a time `t` earlier,
times the table entry `clusterTable S hn G x s J`. -/
noncomputable def branchTopLaw (S : DatedTree n) (hn : 0 < n) (G : RankedHistory n) (x : ℕ) (t : ℝ)
    (J : Finset ℕ) : ℝ :=
  ∑ s ∈ range n, tavareProb (#(nodeCluster S.history x) - #J + s)
    (#(nodeCluster S.history x) - #J) t * clusterTable S hn G x s J

/-- **Cluster law above a node of a dated species tree.** Let `x` be one of the `2 n - 1` nodes of
the dated species tree `S` and `J` a set of steps `c < n - 1` of the ranked gene history `G` whose
clusters contain only genes below `x`. Then, for `t ≥ 0`, the probability that the clusters formed
below the top of a branch of length `t` above `x` are exactly the single genes below `x` and the
clusters of the mergers in `J` is `branchTopLaw S hn G x t J`. As an identity of the two formulas
this holds for all real `t`.

Source: derived here. -/
theorem clusterLaw_speciesSubtree {x : ℕ} (hx : x < 2 * n - 1) (t : ℝ) (hJ : J ⊆ range (n - 1))
    (hz : ∀ c ∈ J, nodeCluster G (n + c) ⊆ nodeCluster S.history x) :
    clusterLaw (withStem t (speciesSubtree S hn x))
      (mergerClusters G (nodeCluster S.history x) J) = branchTopLaw S hn G x t J := by
  by_cases hx' : x < n
  · obtain rfl : J = ∅ := eq_empty_of_forall_notMem fun c hc => by
      have h1 := one_lt_card_nodeCluster G (mem_range.1 (hJ hc))
      have h2 := card_le_card (hz c hc)
      rw [nodeCluster_leaf _ hx', card_singleton] at h2
      omega
    rw [branchTopLaw, nodeCluster_leaf _ hx', speciesSubtree_leaf S hn hx', sum_eq_single 0]
    · simp [clusterLaw, withStem, exitLaw, mergerClusters, clusterTable, hx', tavareProb,
        Nat.descFactorial]
      norm_num
    · intro s _ hs
      simp [clusterTable, hx', hs]
    · intro h
      exact absurd (mem_range.2 (by omega)) h
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hx')
    have hin : i < n - 1 := by omega
    obtain ⟨tA, dA⟩ := speciesSubtree_spec S hn (x := fstChild S.history i)
      (by have := fstChild_lt S.history hin; omega)
    obtain ⟨tB, dB⟩ := speciesSubtree_spec S hn (x := sndChild S.history i)
      (by have := sndChild_lt S.history hin; omega)
    rw [speciesSubtree_merger S hn hin, withStem, clusterLaw_node (distinctLeaves_withStem _ dA)
      (distinctLeaves_withStem _ dB) (by
        rw [taxa_withStem, taxa_withStem, tA, tB]; exact disjoint_nodeCluster_children _ hin),
      branchTopLaw]
    simp only [taxa_withStem, tA, tB, ← nodeCluster_merger S.history hin, card_mergerClusters hJ]
    refine sum_congr rfl fun s _ => ?_
    rw [clusterTable, ite_eq_right (by omega), Nat.add_sub_cancel_left]
    congr 2 <;> omega

/-- **Cluster table before the first merger.** Let `n + i`, with `i < n - 1`, be a divergence of the
dated species tree `S`, with children `a` and `b`, and let `J` be a set of steps `c < n - 1` of the
ranked gene history `G`. Let `J_a` and `J_b` be the subsets of the steps in `J` whose clusters
contain only genes below `a` and only genes below `b`. If `J = J_a ∪ J_b`, then the entry of
`clusterTable` for the node `n + i`, no merger and `J` is the product of the values of
`branchTopLaw` for `a` and `J_a` and for `b` and `J_b`, at the tops of the branches from `a` and `b`
to `n + i`; otherwise it is `0`.

Source: derived here. -/
theorem clusterTable_merger_zero {i : ℕ} (hin : i < n - 1) (hJ : J ⊆ range (n - 1)) :
    clusterTable S hn G (n + i) 0 J =
      let a := fstChild S.history i
      let b := sndChild S.history i
      let Ja := J.filter fun c => nodeCluster G (n + c) ⊆ nodeCluster S.history a
      let Jb := J.filter fun c => nodeCluster G (n + c) ⊆ nodeCluster S.history b
      if Ja ∪ Jb = J then branchTopLaw S hn G a (mergerAge S i - nodeAge S a) Ja *
        branchTopLaw S hn G b (mergerAge S i - nodeAge S b) Jb else 0 := by
  have hA := fstChild_lt S.history hin
  have hB := sndChild_lt S.history hin
  obtain ⟨tA, dA⟩ := speciesSubtree_spec S hn (x := fstChild S.history i) (by omega)
  obtain ⟨tB, dB⟩ := speciesSubtree_spec S hn (x := sndChild S.history i) (by omega)
  dsimp only
  set Ja := J.filter fun c =>
    nodeCluster G (n + c) ⊆ nodeCluster S.history (fstChild S.history i) with hJa
  set Jb := J.filter fun c =>
    nodeCluster G (n + c) ⊆ nodeCluster S.history (sndChild S.history i) with hJb
  have hJa' : Ja ⊆ range (n - 1) := (filter_subset _ _).trans hJ
  have hJb' : Jb ⊆ range (n - 1) := (filter_subset _ _).trans hJ
  have hz := nodeCluster_merger S.history hin
  rw [clusterTable, ite_eq_right (by omega), Nat.add_sub_cancel_left, mergeLaw_zero
    (distinctLeaves_withStem _ dA) (distinctLeaves_withStem _ dB) (by
      rw [taxa_withStem, taxa_withStem, tA, tB]; exact disjoint_nodeCluster_children _ hin)]
  simp only [taxa_withStem, tA, tB]
  rw [filter_mergerClusters (hz ▸ subset_union_left),
    filter_mergerClusters (hz ▸ subset_union_right), ← hJa, ← hJb, union_mergerClusters, ← hz]
  have hiff : mergerClusters G (nodeCluster S.history (n + i)) (Ja ∪ Jb) =
      mergerClusters G (nodeCluster S.history (n + i)) J ↔ Ja ∪ Jb = J := by
    refine ⟨fun h => Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
      fun c hc => ?_, fun h => by rw [h]⟩
    refine mem_of_nodeCluster_mem (G := G) (nodeCluster S.history (n + i))
      (union_subset hJa' hJb') (mem_range.1 (hJ hc)) ?_
    rw [h]
    exact mem_mergerClusters.2 (.inr ⟨c, hc, rfl⟩)
  simp only [hiff]
  rw [clusterLaw_speciesSubtree S hn (by omega) _ hJa' fun c hc => (mem_filter.1 hc).2,
    clusterLaw_speciesSubtree S hn (by omega) _ hJb' fun c hc => (mem_filter.1 hc).2]

/-- **Recursion of the cluster table on the number of mergers.** Let `n + i`, with `i < n - 1`, be a
divergence of the dated species tree `S`, `z` its cluster, and `J` a child-closed set of steps
`c < n - 1` of the ranked gene history `G` (`IsChildClosed`) whose clusters contain only genes below
`n + i`. Then the entry of `clusterTable` for the node `n + i`, `s + 1` mergers and `J` is the sum
over `c ∈ J` of the entries for `n + i`, `s` mergers and `J` without `c`, divided by `C(m + 1, 2)`
with `m = |z| - |J|` (`0` if `|J| ≥ |z|`).

Source: derived here. -/
theorem clusterTable_merger_succ {i : ℕ} (hin : i < n - 1) (s : ℕ) (hJ : J ⊆ range (n - 1))
    (hcl : IsChildClosed G J)
    (hz : ∀ c ∈ J, nodeCluster G (n + c) ⊆ nodeCluster S.history (n + i)) :
    clusterTable S hn G (n + i) (s + 1) J =
      (∑ c ∈ J, clusterTable S hn G (n + i) s (J.erase c)) /
        (#(nodeCluster S.history (n + i)) - #J + 1).choose 2 := by
  have hA := fstChild_lt S.history hin
  have hB := sndChild_lt S.history hin
  obtain ⟨tA, dA⟩ := speciesSubtree_spec S hn (x := fstChild S.history i) (by omega)
  obtain ⟨tB, dB⟩ := speciesSubtree_spec S hn (x := sndChild S.history i) (by omega)
  simp only [clusterTable, show ¬ n + i < n by omega, ite_false, Nat.add_sub_cancel_left]
  rw [mergeLaw_succ (distinctLeaves_withStem _ dA) (distinctLeaves_withStem _ dB) (by
    rw [taxa_withStem, taxa_withStem, tA, tB]; exact disjoint_nodeCluster_children _ hin)
    (isTreeFamily_mergerClusters hJ hcl hz), sum_mergerClusters hJ]
  simp only [taxa_withStem, tA, tB, ← nodeCluster_merger S.history hin, card_mergerClusters hJ]
  congr 1
  · exact sum_congr rfl fun c hc => by rw [erase_mergerClusters hJ hc]
  · congr 2; omega

/-- **Vanishing entries of the cluster table.** Let `n + i`, with `i < n - 1`, be a divergence of
the dated species tree `S`, and let `J` be a set of steps `c < n - 1` of the ranked gene history `G`
that is not child-closed (`IsChildClosed`). Then the entry of `clusterTable` for the node `n + i`,
any number of mergers and `J` is `0`.

Source: derived here. -/
theorem clusterTable_merger_eq_zero {i : ℕ} (hin : i < n - 1) (s : ℕ) (hJ : J ⊆ range (n - 1))
    (hcl : ¬ IsChildClosed G J) : clusterTable S hn G (n + i) s J = 0 := by
  have hA := fstChild_lt S.history hin
  have hB := sndChild_lt S.history hin
  obtain ⟨tA, dA⟩ := speciesSubtree_spec S hn (x := fstChild S.history i) (by omega)
  obtain ⟨tB, dB⟩ := speciesSubtree_spec S hn (x := sndChild S.history i) (by omega)
  obtain ⟨c, x, hc, hx, hxn, hxJ⟩ : ∃ c x, c ∈ J ∧ (x = fstChild G c ∨ x = sndChild G c) ∧
      n ≤ x ∧ x - n ∉ J := by
    simp only [IsChildClosed, not_forall, not_and_or, exists_prop] at hcl
    obtain ⟨c, hc, h | h⟩ := hcl
    · exact ⟨c, _, hc, .inl rfl, h⟩
    · exact ⟨c, _, hc, .inr rfl, h⟩
  simp only [clusterTable, show ¬ n + i < n by omega, ite_false, Nat.add_sub_cancel_left]
  exact mergeLaw_eq_zero (distinctLeaves_withStem _ dA) (distinctLeaves_withStem _ dB)
    (by rw [taxa_withStem, taxa_withStem, tA, tB]; exact disjoint_nodeCluster_children _ hin) s
    (mem_mergerClusters.2 (.inr ⟨c, hc, rfl⟩)) (one_lt_card_nodeCluster G (mem_range.1 (hJ hc)))
    (union_ne_of_child_notMem hJ hc hx hxn hxJ)

/-- **Unranked gene tree probability from the cluster table.** Let `S` be a dated species tree and
`G` a ranked gene history, both with `n ≥ 2` leaves. Under the multispecies coalescent on `S`, the
probability that the gene tree has the set of clades of `G` is the sum over `s < n` of the entries
of `clusterTable` for the last node of `S`, `s` mergers and the set of all mergers of `G`.

Source: derived here. -/
theorem geneTreeProb_eq_sum_clusterTable (hn2 : 2 ≤ n) :
    geneTreeProb (S.toSpeciesTree hn) (· = topology G) =
      ∑ s ∈ range n, clusterTable S hn G (n + (n - 2)) s (range (n - 1)) := by
  have hin : n - 2 < n - 1 := by omega
  have hA := fstChild_lt S.history hin
  have hB := sndChild_lt S.history hin
  rw [toSpeciesTree_eq_speciesSubtree S hn hn2]
  obtain ⟨tA, dA⟩ := speciesSubtree_spec S hn (x := fstChild S.history (n - 2)) (by omega)
  obtain ⟨tB, dB⟩ := speciesSubtree_spec S hn (x := sndChild S.history (n - 2)) (by omega)
  have hroot := nodeCluster_root S.history hn2
  have hcard := Cslib.Bioinformatics.Phylogenetics.Splits.IsBinaryHierarchy.card_add_one
    (topology_isBinaryHierarchy G hn)
  rw [speciesSubtree_merger S hn hin, geneTreeProb_node (distinctLeaves_withStem _ dA)
    (distinctLeaves_withStem _ dB) (by
      rw [taxa_withStem, taxa_withStem, tA, tB]; exact disjoint_nodeCluster_children _ hin) _ (by
      rw [taxa_withStem, taxa_withStem, tA, tB, ← nodeCluster_merger S.history hin, hroot, hcard])]
  refine sum_congr rfl fun s _ => ?_
  simp only [clusterTable, show ¬ n + (n - 2) < n by omega, ite_false, Nat.add_sub_cancel_left,
    hroot, mergerClusters_range hn]

end Domains.Biology.PopulationGenetics.RankedGeneTree
