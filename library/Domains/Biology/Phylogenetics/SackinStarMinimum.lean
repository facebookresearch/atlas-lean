/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.SackinIndex
public import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The star uniquely minimizes the Sackin index

For $n \ge 2$, the star with $n$ leaves is the rooted tree whose $n$ leaves are all children of
the root. Its Sackin index, the sum of the depths of its leaves, is $n$; every rooted tree with
$n$ leaves has Sackin index at least $n$; and a rooted tree with $n$ leaves whose Sackin index is
minimal among the rooted trees with $n$ leaves is the star.

## Conventions

* Rooted trees are finite, have no unary vertices, and are unlabelled, taken up to
  root-preserving isomorphism. A rooted tree with $n$ leaves is given by any of its
  representatives, all of which have $n$ leaves.
* The depth of a vertex is the number of edges on the path from the root to it.
* The representative of the star with $n$ leaves has the vertices $0, 1, \dots, n$, its root $0$
  joined to each other vertex.
-/

public section

open SimpleGraph Finset WantedExt.Biology.SackinIndexWanted

namespace Domains.Biology.Phylogenetics.SackinStarMinimum

-- The children of the centre of the star graph are all the other vertices.
private theorem children_starGraph_zero (n : ℕ) :
    children (starGraph (0 : Fin (n + 1))) 0 0 = univ.erase 0 := by
  classical
  ext w
  simp only [children, mem_filter, mem_univ, true_and, mem_erase, and_true, dist_self, zero_add]
  constructor
  · rintro ⟨h, -⟩
    exact (starGraph_adj_center_iff.1 h).symm
  · intro hw
    exact ⟨starGraph_center_adj (Ne.symm hw),
      dist_eq_one_iff_adj.2 (starGraph_center_adj hw.symm)⟩

-- A vertex of the star graph other than the centre has no children.
private theorem children_starGraph_ne {n : ℕ} {v : Fin (n + 1)} (hv : v ≠ 0) :
    children (starGraph (0 : Fin (n + 1))) 0 v = ∅ := by
  classical
  ext w
  simp only [children, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
  intro h
  have hw : w = 0 := by
    rw [starGraph_adj] at h
    exact h.2.resolve_left hv
  subst hw
  rw [dist_self, dist_eq_one_iff_adj.2 (starGraph_center_adj (Ne.symm hv))]
  omega

/-- **The star with $n$ leaves.** For $n \ge 2$, the star $T^{\mathrm{star}}_n$ is the rooted
tree whose $n$ leaves are all children of the root. As a representative, its vertices are
$0, 1, \dots, n$, its root is $0$, and its edges join the root to each of the other $n$ vertices.
It has no unary vertex: the root has $n \ge 2$ children and the other vertices have none.

Source: as defined on the repository page [The star uniquely minimizes the Sackin
index](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/phylogenetics/tree-shape-and-balance/sackin-and-colless-building-blocks/sackin-index-of-tree-balance/star-uniquely-minimizes-the-sackin-index.md),
which credits [M. Fischer, *Extremal values of the Sackin tree balance index* (Section 2
(p. 520), for the star)][fischer2021extremal] (not read; unverified). -/
noncomputable def star (n : ℕ) (hn : 2 ≤ n) : RootedTreeRep where
  vertexCount := n + 1
  graph := starGraph 0
  root := 0
  isTree := isTree_starGraph 0
  noUnary := by
    intro v
    by_cases hv : v = 0
    · subst hv
      right
      rw [children_starGraph_zero, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    · left
      rw [children_starGraph_ne hv, card_empty]

/-- **The leaves of the star are the children of its root.** For $n \ge 2$, the star
$T^{\mathrm{star}}_n$ has $n + 1$ vertices; two of its vertices are adjacent exactly when they are
distinct and one of them is the root; the children of the root are all the other vertices; and
the leaves are exactly the vertices other than the root. So the $n$ leaves of the star are all
children of the root.

Source: Derived here from the repository page [The star uniquely minimizes the Sackin
index](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/phylogenetics/tree-shape-and-balance/sackin-and-colless-building-blocks/sackin-index-of-tree-balance/star-uniquely-minimizes-the-sackin-index.md),
which credits [M. Fischer, *Extremal values of the Sackin tree balance index* (Section 2
(p. 520), for the star)][fischer2021extremal] (not read; unverified). -/
theorem star_spec {n : ℕ} (hn : 2 ≤ n) :
    (star n hn).vertexCount = n + 1 ∧
    (∀ v w, (star n hn).graph.Adj v w ↔ v ≠ w ∧ (v = (star n hn).root ∨ w = (star n hn).root)) ∧
    children (star n hn).graph (star n hn).root (star n hn).root = univ.erase (star n hn).root ∧
    leaves (star n hn) = univ.erase (star n hn).root := by
  refine ⟨rfl, fun v w => starGraph_adj, children_starGraph_zero n, ?_⟩
  classical
  have key : ∀ v : Fin (n + 1), children (starGraph (0 : Fin (n + 1))) 0 v = ∅ ↔ v ≠ 0 := by
    intro v
    constructor
    · rintro h rfl
      rw [children_starGraph_zero, ← card_eq_zero, card_erase_of_mem (mem_univ _), card_univ,
        Fintype.card_fin] at h
      omega
    · exact children_starGraph_ne
  ext v
  simp only [leaves, mem_filter, mem_univ, true_and, mem_erase, and_true]
  exact key v

-- If a rooted tree has a vertex other than its root, the root has a child, so it is not a leaf.
private theorem root_notMem_leaves {T : RootedTreeRep} {x : Fin T.vertexCount}
    (hne : x ≠ T.root) : T.root ∉ leaves T := by
  classical
  obtain ⟨p⟩ := T.isTree.connected.preconnected T.root x
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ w _ h _ =>
    intro hr
    simp only [leaves, mem_filter, mem_univ, true_and] at hr
    have hw : w ∈ children T.graph T.root T.root := by
      simp only [children, mem_filter, mem_univ, true_and, dist_self, zero_add]
      exact ⟨h, dist_eq_one_iff_adj.2 h⟩
    rw [hr] at hw
    exact Finset.notMem_empty _ hw

-- With at least two leaves, every leaf is at depth at least one.
private theorem one_le_depth {T : RootedTreeRep} (h : 2 ≤ (leaves T).card) :
    ∀ x ∈ leaves T, 1 ≤ depth T x := by
  obtain ⟨y, -, hy⟩ := exists_mem_ne (show 1 < (leaves T).card by omega) T.root
  have hroot := root_notMem_leaves hy
  intro x hx
  have hne : T.root ≠ x := fun he => hroot (he ▸ hx)
  exact T.isTree.connected.pos_dist_of_ne hne

-- A rooted tree with at least two leaves, all at depth one, is the star graph centred at its
-- root, and its leaves are the vertices other than the root.
private theorem eq_starGraph_of_depth_eq_one {T : RootedTreeRep} (h : 2 ≤ (leaves T).card)
    (hone : ∀ x ∈ leaves T, depth T x = 1) :
    T.graph = starGraph T.root ∧ leaves T = univ.erase T.root := by
  classical
  obtain ⟨y, -, hy⟩ := exists_mem_ne (show 1 < (leaves T).card by omega) T.root
  have hroot := root_notMem_leaves hy
  have hle : ∀ u, depth T u ≤ 1 := by
    obtain ⟨v, -, hv⟩ := exists_max_image univ (depth T) ⟨T.root, mem_univ _⟩
    suffices hv1 : depth T v ≤ 1 from fun u => (hv u (mem_univ u)).trans hv1
    by_contra hv2
    have hleaf : v ∈ leaves T := by
      simp only [leaves, mem_filter, mem_univ, true_and]
      refine eq_empty_of_forall_notMem fun w hw => ?_
      simp only [children, mem_filter, mem_univ, true_and] at hw
      have := hv w (mem_univ w)
      simp only [depth] at this hv2
      omega
    exact hv2 (hone v hleaf).le
  have hadj : T.graph.IsUniversal T.root := fun w hw => by
    have h1 := T.isTree.connected.pos_dist_of_ne hw
    have h2 := hle w
    simp only [depth] at h2
    exact dist_eq_one_iff_adj.1 (by omega)
  refine ⟨eq_starGraph_of_isUniversal_of_cliqueFree_three hadj
    T.isTree.isAcyclic.cliqueFree_three, ?_⟩
  ext v
  simp only [mem_erase, mem_univ, and_true]
  constructor
  · rintro hv rfl
    exact hroot hv
  · intro hv
    simp only [leaves, mem_filter, mem_univ, true_and]
    refine eq_empty_of_forall_notMem fun w hw => ?_
    simp only [children, mem_filter, mem_univ, true_and] at hw
    have := hle w
    have h1 := T.isTree.connected.pos_dist_of_ne (Ne.symm hv)
    simp only [depth] at this
    omega

/-- **The star uniquely minimizes the Sackin index.** Consider finite rooted trees with no unary
vertices, unlabelled and taken up to root-preserving isomorphism, and the Sackin index
$\mathcal S(T)$ of such a tree $T$, the sum of the depths of its leaves, where the depth of a
vertex is the number of edges on the path from the root to it. Let $n \ge 2$ and let
$T^{\mathrm{star}}_n$ be the star, the rooted tree whose $n$ leaves are all children of the root.
Then:
1. $T^{\mathrm{star}}_n$ has $n$ leaves;
2. $\mathcal S(T^{\mathrm{star}}_n) = n$;
3. every rooted tree $T$ with $n$ leaves has $\mathcal S(T^{\mathrm{star}}_n) \le \mathcal S(T)$,
   so the star minimizes the Sackin index among the rooted trees with $n$ leaves;
4. a rooted tree with $n$ leaves whose Sackin index is minimal among the rooted trees with $n$
   leaves is $T^{\mathrm{star}}_n$.

Source: Derived here from the repository page [The star uniquely minimizes the Sackin
index](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/phylogenetics/tree-shape-and-balance/sackin-and-colless-building-blocks/sackin-index-of-tree-balance/star-uniquely-minimizes-the-sackin-index.md),
which credits [M. Fischer, *Extremal values of the Sackin tree balance index* (Section 2
(p. 520), for the star; Section 4.1, Theorem 5 (p. 532), for the minimizer and its
value)][fischer2021extremal] (not read; unverified). -/
theorem star_uniquely_minimizes_sackinIndex {n : ℕ} (hn : 2 ≤ n) :
    (leaves (star n hn)).card = n ∧
    sackinIndex.1 (Quotient.mk rootedTreeSetoid (star n hn)) = n ∧
    (∀ T : RootedTreeRep, (leaves T).card = n →
      sackinIndex.1 (Quotient.mk rootedTreeSetoid (star n hn)) ≤
        sackinIndex.1 (Quotient.mk rootedTreeSetoid T)) ∧
    (∀ T : RootedTreeRep, (leaves T).card = n →
      (∀ U : RootedTreeRep, (leaves U).card = n →
        sackinIndex.1 (Quotient.mk rootedTreeSetoid T) ≤
          sackinIndex.1 (Quotient.mk rootedTreeSetoid U)) →
      Quotient.mk rootedTreeSetoid T = Quotient.mk rootedTreeSetoid (star n hn)) := by
  obtain ⟨hcount, -, -, hleaves⟩ := star_spec hn
  have hcard : (leaves (star n hn)).card = n := by
    rw [hleaves, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hcount]
    rfl
  have hS : sackinIndex.1 (Quotient.mk rootedTreeSetoid (star n hn)) = n := by
    rw [sackinIndex.2]
    calc ∑ x ∈ leaves (star n hn), depth (star n hn) x = ∑ _x ∈ leaves (star n hn), 1 :=
          sum_congr rfl fun x hx => by
            rw [hleaves, mem_erase] at hx
            exact dist_eq_one_iff_adj.2 (starGraph_center_adj (Ne.symm hx.1))
      _ = n := by rw [← card_eq_sum_ones, hcard]
  have hlow : ∀ T : RootedTreeRep, (leaves T).card = n →
      n ≤ sackinIndex.1 (Quotient.mk rootedTreeSetoid T) := by
    intro T hT
    rw [sackinIndex.2, ← hT, card_eq_sum_ones]
    exact sum_le_sum (one_le_depth (by omega))
  refine ⟨hcard, hS, fun T hT => by rw [hS]; exact hlow T hT, fun T hT hmin => ?_⟩
  have hT2 : 2 ≤ (leaves T).card := by omega
  have hSn : sackinIndex.1 (Quotient.mk rootedTreeSetoid T) = n :=
    le_antisymm ((hmin (star n hn) hcard).trans hS.le) (hlow T hT)
  have hone : ∀ x ∈ leaves T, depth T x = 1 := by
    have hsum : ∑ x ∈ leaves T, 1 = ∑ x ∈ leaves T, depth T x := by
      rw [← card_eq_sum_ones, hT, ← sackinIndex.2, hSn]
    exact fun x hx => ((sum_eq_sum_iff_of_le (one_le_depth hT2)).1 hsum x hx).symm
  obtain ⟨hG, hL⟩ := eq_starGraph_of_depth_eq_one hT2 hone
  have hV : T.vertexCount = n + 1 := by
    have := hT
    rw [hL, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    have := T.root.isLt
    omega
  let e : Fin T.vertexCount ≃ Fin (n + 1) :=
    (finCongr hV).trans (Equiv.swap (finCongr hV T.root) 0)
  have he : e T.root = 0 := Equiv.swap_apply_left _ _
  refine Quotient.sound ⟨⟨e, fun {a b} => ?_⟩, he⟩
  change (starGraph (0 : Fin (n + 1))).Adj (e a) (e b) ↔ T.graph.Adj a b
  rw [hG, starGraph_adj, starGraph_adj, ← he, e.injective.ne_iff, e.injective.eq_iff,
    e.injective.eq_iff]

end Domains.Biology.Phylogenetics.SackinStarMinimum
