/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.GeneNetworks.KShortestPseudoTree.Basic
public import CSLibExt.Bioinformatics.GeneNetworks.KShortestPseudoTree.ChainExample

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Dummy nodes and size of the k-shortest-paths pseudo tree

Shih and Parthasarathy (2012, §4.2) store the top-$k$ shortest simple paths from a source to
every vertex of a directed graph in a pseudo tree. This module states their Theorems 1 and 2
together with the identification of the pseudo tree for $k = 1$ with the shortest-path tree, under
the assumptions that edge lengths are nonnegative and that distinct simple paths from the source to
the same vertex have distinct lengths.

## Main result

* `pseudoTree_dummy_structure_and_size`: under these assumptions, the dummy-node structure; exactly
  $(n-1)k$ path nodes when every vertex other than the source has at least $k$ simple paths from
  it; at most $n^2 k$ nodes for $k \ge 1$, and graphs attaining that order for each fixed
  $k \ge 2$; and the case $k = 1$.

## References

* Y.-K. Shih and S. Parthasarathy, "A single source k-shortest paths algorithm to infer regulatory
  pathways in a gene network", *Bioinformatics* 28 (2012), i49–i58, §4.2.
-/

@[expose] public section

namespace Cslib.Bioinformatics.GeneNetworks.KShortestPseudoTree

/-- **Dummy nodes and size of the k-shortest-paths pseudo tree.** Let $G$ be a digraph on a finite
set of $n$ vertices with a source $s$ and a length $d(u, v) \ge 0$ on each edge $(u, v)$, such that
distinct simple paths from $s$ to the same vertex have distinct lengths. Paths are lists of
vertices, the top-$k$ shortest paths to a vertex $a$ are the simple paths from $s$ to $a$ with
fewer than $k$ strictly shorter simple paths from $s$ to $a$, and the pseudo tree is the trie of
the top-$k$ shortest paths to the vertices other than $s$: the root $[s]$ and the nonempty
prefixes of those paths, each tree node being its own tree-path. A tree node other than the root
is a path node if its tree-path is a top-$k$ shortest path to its last vertex, and a dummy node
otherwise.

1. (Dummy-node structure.) Let $P$ be a top-$k$ shortest path to a vertex $a$ whose prefix of
   length $i + 1$, ending at the vertex $B = P_i$, is a dummy node. Then every top-$k$ shortest
   path $Q$ to $B$ either contains a vertex other than $B$ of the suffix of $P$ that starts at $B$,
   or is a prefix of a top-$k$ shortest path to $a$.
2. (Size.) If every vertex other than $s$ has at least $k$ simple paths from $s$, the pseudo tree
   has exactly $(n - 1) k$ path nodes. For $k \ge 1$ it has at most $n^2 k$ nodes. For each
   $k \ge 2$ there is a constant $c > 0$, depending on $k$, such that for every $N$ some digraph
   on a finite set $W$ of at least $N$ vertices, with a source, nonnegative edge lengths and
   distinct lengths for distinct simple paths from its source to the same vertex, has a pseudo tree
   with at least $c\, |W|^2 k$ nodes. As $c$ depends on $k$, this says that the order $|W|^2 k$ is
   attained for each fixed $k \ge 2$.
3. (The case $k = 1$.) The pseudo tree for $k = 1$ is the shortest-path tree: every tree-path is a
   shortest simple path from $s$ to its last vertex, distinct tree nodes have distinct last
   vertices, every vertex reachable from $s$ is the last vertex of a tree node, and the tree has
   exactly $n$ nodes when every vertex is reachable from $s$.

Source: Y.-K. Shih and S. Parthasarathy, "A single source k-shortest paths algorithm to infer
regulatory pathways in a gene network", *Bioinformatics* 28 (2012), i49–i58, §4.2, Definitions 1–3
and Theorems 1 and 2. The source uses the assumption of distinct lengths without stating it, and
its graphs for the lower bound (Fig. 3) have paths of equal length; the graphs here are a variant
with distinct lengths. -/
theorem pseudoTree_dummy_structure_and_size {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (d : V → V → ℝ) (s : V) (hd : ∀ u v, G.Adj u v → 0 ≤ d u v)
    (hinj : ∀ a, Set.InjOn (pathLength d) (simplePaths G s a)) (k : ℕ) :
    (∀ a (P : List V), P ∈ topPaths G d s k a → ∀ i (hi : i < P.length),
      IsDummyNode G d s k (P.take (i + 1)) → ∀ Q ∈ topPaths G d s k P[i],
        (∃ x ∈ Q, x ≠ P[i] ∧ x ∈ P.drop i) ∨ ∃ R ∈ topPaths G d s k a, Q <+: R) ∧
    ((∀ a, a ≠ s → k ≤ (simplePaths G s a).card) →
      {p | IsPathNode G d s k p}.ncard = (Fintype.card V - 1) * k) ∧
    (1 ≤ k → (pseudoTree G d s k).card ≤ Fintype.card V ^ 2 * k) ∧
    (2 ≤ k → ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (G' : Digraph W) (d' : W → W → ℝ) (s' : W), N ≤ Fintype.card W ∧
      (∀ u v, G'.Adj u v → 0 ≤ d' u v) ∧ (∀ a, Set.InjOn (pathLength d') (simplePaths G' s' a)) ∧
      c * (Fintype.card W : ℝ) ^ 2 * k ≤ (pseudoTree G' d' s' k).card) ∧
    ((∀ p ∈ pseudoTree G d s 1, ∀ b, p.getLast? = some b →
        IsSimplePath G s b p ∧ ∀ q ∈ simplePaths G s b, pathLength d p ≤ pathLength d q) ∧
      (∀ p ∈ pseudoTree G d s 1, ∀ p' ∈ pseudoTree G d s 1, p.getLast? = p'.getLast? → p = p') ∧
      (∀ b, (simplePaths G s b).Nonempty → ∃ p ∈ pseudoTree G d s 1, p.getLast? = some b) ∧
      ((∀ b, (simplePaths G s b).Nonempty) → (pseudoTree G d s 1).card = Fintype.card V)) := by
  refine ⟨fun a P hP i hi hB Q hQ =>
    exists_mem_drop_or_exists_prefix_mem_topPaths_of_isDummyNode hP hi hB hQ,
    ncard_isPathNode hinj, card_pseudoTree_le hinj, fun hk => ?_, pseudoTree_one hd hinj⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨1 / (16 * k), by positivity, fun N => ?_⟩
  obtain ⟨W, hW, hWd, G', d', s', hN, hd', hinj', hcard⟩ :=
    ChainExample.exists_card_pseudoTree_ge hk N
  refine ⟨W, hW, hWd, G', d', s', hN, hd', hinj', ?_⟩
  calc 1 / (16 * (k : ℝ)) * (Fintype.card W : ℝ) ^ 2 * (k : ℝ)
        = (Fintype.card W : ℝ) ^ 2 / 16 := by field_simp
    _ ≤ ((pseudoTree G' d' s' k).card : ℝ) := hcard

end Cslib.Bioinformatics.GeneNetworks.KShortestPseudoTree
