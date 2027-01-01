/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.RankedGeneTreeMergers
public import MathlibExt.Combinatorics.SimpleGraph.WeightedDistance
import Mathlib.Data.List.GetD

/-!
# Ranked nearest neighbour interchange

Use `RankedHistory (n + 1)` for a tree with `n + 1` labelled leaves and `n` internal nodes.
Starting with the singleton leaves at rank zero, each step joins an unordered pair of current
subtrees. Step `i` creates node `n + 1 + i` of rank `i + 1`. The pair uses positions in the
current list, not extra labels on the nodes: the new subtree replaces the earlier position and
the later one disappears. Reading the siblings in increasing order of parent rank recovers these
choices from the tree, independently of how the children are drawn. The vertex count is thus
`card_rankedHistory_mul_two_pow`, including the unique one-leaf tree when `n = 0`.

A rank move exchanges the clusters at two consecutive ranks when they are disjoint. An
interchange applies when, in both trees, the node of the lower of two consecutive ranks is a
child of the node of the higher rank; the two trees then differ in the cluster at the lower rank
and agree at every other rank.
The underlying `graph` is independent of the price of a rank move; `weight` supplies the prices.

## References

* [L. Collienne and A. Gavryushkin, *Computing nearest neighbour interchange distances
  between ranked phylogenetic trees*
  (Definitions and background results)][collienne2021rnni] (not read; unverified).
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.RNNI

open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.RankedGeneTree
open scoped NNReal ENNReal

variable {n : ℕ} {T R : RankedHistory (n + 1)}

/-- **Cluster representation.** For a ranked binary tree on $n+1$ labelled leaves, entry
$i=0,\ldots,n-1$ is the leaf set below the internal node of rank $i+1$.

Source: [L. Collienne and A. Gavryushkin, *Computing nearest neighbour interchange distances
between ranked phylogenetic trees*
(Definitions and background results)][collienne2021rnni] (not read; unverified). -/
def clusters (T : RankedHistory (n + 1)) (i : Fin n) : Finset (Fin (n + 1)) :=
  nodeCluster T (n + 1 + i.val)

open Finset MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent in
/-- **The ordered clusters determine the tree.** Two ranked binary trees on $n+1$ labelled
leaves with the same cluster at each internal rank are equal as unordered merger histories.

Source: [L. Collienne and A. Gavryushkin, *Computing nearest neighbour interchange distances
between ranked phylogenetic trees*
(Definitions and background results)][collienne2021rnni] (not read; unverified). -/
theorem clusters_injective (n : ℕ) : Function.Injective (clusters (n := n)) := by
  intro T R he
  -- Recover each merged pair by taking the positions of the leaves of its cluster.
  have same (t : ℕ) (ht : t ≤ n) : blocksAfter T t = blocksAfter R t := by
    induction t with
    | zero => simp [blocksAfter]
    | succ t ih =>
      have ht' : t < n + 1 - 1 := by omega
      have prev := ih ht'.le
      obtain ⟨hlen, pos, hpos⟩ := blocksAfter_spec T ht'.le
      have img (j : ℕ) (hj : j < n + 1 - t) :
          ((blocksAfter T t).getD j ∅).image pos = {j} := by
        have hj' : j < (blocksAfter T t).length := by rwa [hlen]
        rw [List.getD_eq_getElem _ _ hj']
        have hb : (blocksAfter T t)[j] ∈ topology T := by
          rw [topology_eq_cladesAlong, cladesAlong]
          exact mem_biUnion.mpr ⟨t, mem_range.mpr (by omega),
            List.mem_toFinset.mpr (List.getElem_mem hj')⟩
        obtain ⟨a, ha⟩ := ((topology_isBinaryHierarchy T (by omega)).2.1 _ hb).1
        ext k
        rw [mem_image, mem_singleton]
        exact ⟨fun ⟨x, hx, hk⟩ => hk.symm.trans (((hpos x).2 j hj').mp hx).symm,
          fun hk => ⟨a, ha, (((hpos a).2 j hj').mp ha).symm.trans hk.symm⟩⟩
      have e := congrFun he ⟨t, by omega⟩
      simp only [clusters, nodeCluster, Nat.not_lt_of_ge (Nat.le_add_right _ _), dite_false,
        Nat.add_sub_cancel_left, ← prev] at e
      simp only [mergeLo, mergeHi, ht', dite_true] at e
      obtain ⟨hlt, hhi⟩ := pairLo_lt_pairHi (T ⟨t, ht'⟩)
      obtain ⟨hlt', hhi'⟩ := pairLo_lt_pairHi (R ⟨t, ht'⟩)
      have ep := congrArg (Finset.image pos) e
      rw [image_union, image_union, img _ (hlt.trans hhi), img _ hhi,
        img _ (hlt'.trans hhi'), img _ hhi', singleton_union, singleton_union] at ep
      have a := ep ▸ mem_insert_self (pairLo (T ⟨t, ht'⟩)) {pairHi (T ⟨t, ht'⟩)}
      have b := ep ▸ mem_insert_of_mem (b := pairLo (T ⟨t, ht'⟩))
        (mem_singleton_self (pairHi (T ⟨t, ht'⟩)))
      simp only [mem_insert, mem_singleton] at a b
      rw [blocksAfter_succ T ht', blocksAfter_succ R ht', prev]
      congr 1 <;> omega
  apply partitionsOf_injective
  unfold partitionsOf blocksOf
  exact congrArg (List.map List.toFinset) (List.map_congr_left fun i hi =>
    same i (Nat.le_of_lt_succ (List.mem_range.mp hi)))

/-- **Rank move.** Two ranked trees on $n+1$ labelled leaves differ by interchanging two
consecutive internal ranks whose clusters are disjoint.

Source: [L. Collienne and A. Gavryushkin, *Computing nearest neighbour interchange distances
between ranked phylogenetic trees*
(Definitions and background results)][collienne2021rnni] (not read; unverified). -/
def RankMove (T R : RankedHistory (n + 1)) : Prop :=
  ∃ i j : Fin n, i.val + 1 = j.val ∧ Disjoint (clusters T i) (clusters T j) ∧
    clusters T i = clusters R j ∧ clusters T j = clusters R i ∧
    ∀ k, k ≠ i → k ≠ j → clusters T k = clusters R k

/-- **Nearest neighbour interchange.** Two ranked trees on $n+1$ labelled leaves admit a
rank $1\le t<n$ such that the rank-$t$ node is a child of the rank-$(t+1)$ node in each
tree. Their clusters at rank $t$ differ, but contracting this edge in both trees leaves
identical clusters at all remaining ranks.

Source: [L. Collienne and A. Gavryushkin, *Computing nearest neighbour interchange distances
between ranked phylogenetic trees*
(Definitions and background results)][collienne2021rnni] (not read; unverified). -/
def NNIMove (T R : RankedHistory (n + 1)) : Prop :=
  ∃ i j : Fin n, i.val + 1 = j.val ∧
    (fstChild T j = n + 1 + i.val ∨ sndChild T j = n + 1 + i.val) ∧
    (fstChild R j = n + 1 + i.val ∨ sndChild R j = n + 1 + i.val) ∧
    clusters T i ≠ clusters R i ∧ ∀ k, k ≠ i → clusters T k = clusters R k

instance instDecidableRankMove (T R : RankedHistory (n + 1)) : Decidable (RankMove T R) := by
  unfold RankMove
  infer_instance

instance instDecidableNNIMove (T R : RankedHistory (n + 1)) : Decidable (NNIMove T R) := by
  unfold NNIMove
  infer_instance

theorem RankMove.symm (h : RankMove T R) : RankMove R T := by
  obtain ⟨i, j, hij, hd, hi, hj, hk⟩ := h
  exact ⟨i, j, hij, by rw [← hi, ← hj]; exact hd.symm, hj.symm, hi.symm,
    fun k hki hkj => (hk k hki hkj).symm⟩

theorem NNIMove.symm (h : NNIMove T R) : NNIMove R T := by
  obtain ⟨i, j, hij, ht, hr, hi, hk⟩ := h
  exact ⟨i, j, hij, hr, ht, hi.symm, fun k hki => (hk k hki).symm⟩

-- Both swapped ranks change, whereas contracting an edge forgets only one rank.
theorem RankMove.changes_two (h : RankMove T R) :
    ∃ i j, i ≠ j ∧ clusters T i ≠ clusters R i ∧ clusters T j ≠ clusters R j := by
  obtain ⟨i, j, hij, _, hi, hj, _⟩ := h
  have hne : clusters T i ≠ clusters T j := fun e => by
    have := eq_of_nodeCluster_merger_eq (h := T) i.isLt j.isLt e
    omega
  exact ⟨i, j, by omega, fun e => hne (e.trans hj.symm), fun e => hne (hi.trans e.symm)⟩

theorem NNIMove.not_rankMove (h : NNIMove T R) : ¬RankMove T R := by
  obtain ⟨k, _, _, _, _, _, hk⟩ := h
  intro hr
  obtain ⟨i, j, hij, hi, hj⟩ := hr.changes_two
  by_cases e : i = k
  · subst k
    exact hj (hk j hij.symm)
  · exact hi (hk i e)

/-- **RNNI graph** on $n+1$ labelled leaves. The vertices are ranked rooted binary trees
encoded by their unordered mergers. An edge is a swap of consecutive ranks on nonadjacent
nodes or an interchange on an edge between consecutive ranks. Prices do not affect adjacency.

Source: [L. Collienne and A. Gavryushkin, *Computing nearest neighbour interchange distances
between ranked phylogenetic trees*
(Definitions and background results)][collienne2021rnni] (not read; unverified). -/
def graph (n : ℕ) : SimpleGraph (RankedHistory (n + 1)) where
  Adj T R := RankMove T R ∨ NNIMove T R
  symm := ⟨fun _ _ h => h.imp RankMove.symm NNIMove.symm⟩
  loopless := ⟨by
    rintro T (h | h)
    · obtain ⟨_, _, _, hne, _⟩ := h.changes_two
      exact hne rfl
    · obtain ⟨_, _, _, _, _, hne, _⟩ := h
      exact hne rfl⟩

instance instDecidableAdj (n : ℕ) : DecidableRel (graph n).Adj :=
  fun T R => inferInstanceAs (Decidable (RankMove T R ∨ NNIMove T R))

/-- **RNNI edge weights.** For $\rho\ge 0$, a rank move costs $\rho$ and an interchange
costs one. The value one on nonedges is not used in any walk.

Source: [L. Collienne and A. Gavryushkin, *Computing nearest neighbour interchange distances
between ranked phylogenetic trees*
(Definitions and background results)][collienne2021rnni] (not read; unverified). -/
def weight (ρ : ℝ≥0) : Sym2 (RankedHistory (n + 1)) → ℝ≥0 :=
  Sym2.lift ⟨fun T R => if RankMove T R then ρ else 1, fun T R => by
    simp only [show RankMove T R ↔ RankMove R T from ⟨RankMove.symm, RankMove.symm⟩]⟩

theorem RankMove.weight_eq (h : RankMove T R) (ρ : ℝ≥0) : weight ρ s(T, R) = ρ := by
  simp [weight, h]

theorem NNIMove.weight_eq (h : NNIMove T R) (ρ : ℝ≥0) : weight ρ s(T, R) = 1 := by
  simp [weight, h.not_rankMove]

@[simp] theorem weight_one (e : Sym2 (RankedHistory (n + 1))) : weight 1 e = 1 := by
  induction e using Sym2.ind with
  | _ T R => simp [weight]

/-- **RNNI distance** at rank price $\rho\ge 0$ on $n+1$ labelled leaves: the infimum of
walk costs with interchanges priced at one, using $\infty$ for unreachable pairs.

Source: [L. Collienne and A. Gavryushkin, *Computing nearest neighbour interchange distances
between ranked phylogenetic trees*
(Definitions and background results)][collienne2021rnni] (not read; unverified). -/
noncomputable def distance (ρ : ℝ≥0) (T R : RankedHistory (n + 1)) : ℝ≥0∞ :=
  (graph n).weightedDist (weight ρ) T R

end Domains.Biology.Phylogenetics.RNNI
