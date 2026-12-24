/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.DisplayGraph
public import MathlibExt.Combinatorics.Graph.GraphMinor
public import MathlibExt.Combinatorics.SimpleGraph.Ladder
public import MathlibExt.Combinatorics.SimpleGraph.TreeDecomposition

/-!
# Lengthening ladders preserves treewidth (wanted)

Chaplick, Kelk, Meuwese, Mihalák and Stamoulis prove that adding any number of rungs to a ladder of
length at least `4` in a graph leaves its treewidth unchanged, and that length `3` is enough when
the treewidth is at least `4`, but not in general. A consequence concerns the minimal forbidden
minors for the graphs of treewidth at most `t`: none of them contains a ladder longer than `4`.
For the display graph of two distinct unrooted binary phylogenetic trees, the subtree and common
chain reductions, with common chains reduced to four taxa, leave its treewidth unchanged, and
reducing common chains to three taxa can lower it.

## Implementation notes

* A graph containing a ladder of length `k` is, up to isomorphism, a graph
  `SimpleGraph.attachLadder R N k` (`SimpleGraph.containsLadder_iff_exists_iso_attachLadder`), and
  lengthening the ladder to length `k'` gives `attachLadder R N k'`. The statement therefore
  compares `attachLadder R N k` with `attachLadder R N k'`.
* Treewidth is main's predicate `SimpleGraph.HasTreewidthAtMost G m` (`tw(G) ≤ m`): the treewidth
  is unchanged when the two graphs satisfy it for the same `m`, and `tw(G) ≥ 4` is
  `¬ G.HasTreewidthAtMost 3`. The graphs are finite, as in the source.
* Minors are main's `MetaMathlibExt.IsMinor` on finite graphs (`MetaMathlibExt.FinGraph`). A
  minimal forbidden minor for the graphs of treewidth at most `t` has treewidth larger than `t`,
  while every minor `H` of it of which it is not itself a minor (a proper minor) has treewidth at
  most `t`.
* In item 4 a long ladder is one longer than `4`, the length to which the source reduces
  ladders.
* The reductions of pairs of trees are those of `Domains.Biology.Phylogenetics.DisplayGraph`
  (`ReductionStep`), and their exhaustive application is a finite sequence of reduction steps
  (`Relation.ReflTransGen`) that ends at a pair to which neither reduction applies
  (`IsReducedPair`).

## References

* [S. Chaplick, S. Kelk, R. Meuwese, M. Mihalák and G. Stamoulis, *Snakes and ladders: a treewidth
  story* (abstract, p. 1, and Section 1, p. 3: minimal forbidden minors; Theorem 2, p. 5;
  Theorem 3, p. 13; Section 4 and Fig. 5, p. 14; Section 5, pp. 18–21: Theorem 4 and
  Fig. 9)][chaplick2024snakes] (not read; unverified)
-/

public section

namespace WantedExt.Combinatorics.LadderTreewidthWanted

open SimpleGraph MetaMathlibExt

/-- **Lengthening ladders preserves treewidth.** Let $R$ be a finite graph on a type $W$, let
$N_{i,e} \subseteq W$ be sets of its vertices for $i, e \in \{0, 1\}$, and let $k$ be a natural
number. Let $G_k$ be `attachLadder R N k`: the graph $R$, the ladder of length $k$ (the
$2 \times (k + 1)$ grid graph, with vertices $(i, j)$ for the rows $i \in \{0, 1\}$ and the
columns $j \in \{0, \dots, k\}$), and, for each row $i$, an edge from every $w \in N_{i,0}$ to
the corner $(i, 0)$ and from every $w \in N_{i,1}$ to the corner $(i, k)$. Every finite graph
containing a ladder of length $k$ is of this form up to isomorphism (derived here), and for
$k' \ge k$ the graph $G_{k'}$, with the same $R$ and the same sets $N_{i,e}$, is the graph with the
ladder lengthened to length $k'$. Write $\mathrm{tw}$ for the treewidth.

1. If $k \ge 3$ and $\mathrm{tw}(G_k) \ge 4$, then $\mathrm{tw}(G_{k'}) = \mathrm{tw}(G_k)$ for
   every $k' \ge k$.
2. If $k \ge 4$, then $\mathrm{tw}(G_{k'}) = \mathrm{tw}(G_k)$ for every $k' \ge k$.
3. The constant $4$ in item 2 cannot be lowered to $3$: there are a finite graph $R$ and sets
   $N_{i,e}$ with $\mathrm{tw}(G_3) = 3$ and $\mathrm{tw}(G_4) = 4$.
4. For every natural number $t$, a minimal forbidden minor for the class of graphs of treewidth at
   most $t$, that is, a finite graph of treewidth larger than $t$ all of whose proper minors have
   treewidth at most $t$, contains no ladder of length larger than $4$.

Here $\mathrm{tw}(G) \le m$ is `HasTreewidthAtMost G m`, a proper minor of $G$ is a minor $H$ of
$G$ (`IsMinor H G`) such that $G$ is not a minor of $H$, and containing a ladder is
`ContainsLadder`.

Source: [S. Chaplick, S. Kelk, R. Meuwese, M. Mihalák and G. Stamoulis, *Snakes and ladders: a
treewidth story* (Theorem 2, p. 5, for item 1 and Theorem 3, p. 13, for item 2, where a ladder is
lengthened by inserting rungs as in Fig. 2, p. 5; Section 4 and Fig. 5, p. 14, for item 3; the
abstract, p. 1, and Section 1, p. 3, for item 4, which the authors draw from the reduction of
ladders to length 4)][chaplick2024snakes] (not read; unverified). -/
theorem_wanted ladder_lengthening_preserves_treewidth :
    -- Item 1 (the source's Theorem 2).
    (∀ (W : Type) [Finite W] (R : SimpleGraph W) (N : Fin 2 → Fin 2 → Set W) (k k' : ℕ),
      3 ≤ k → k ≤ k' → ¬ (attachLadder R N k).HasTreewidthAtMost 3 →
      ∀ m, (attachLadder R N k').HasTreewidthAtMost m ↔
        (attachLadder R N k).HasTreewidthAtMost m) ∧
    -- Item 2 (the source's Theorem 3).
    (∀ (W : Type) [Finite W] (R : SimpleGraph W) (N : Fin 2 → Fin 2 → Set W) (k k' : ℕ),
      4 ≤ k → k ≤ k' →
      ∀ m, (attachLadder R N k').HasTreewidthAtMost m ↔
        (attachLadder R N k).HasTreewidthAtMost m) ∧
    -- Item 3 (the source's Section 4 and Fig. 5).
    (∃ (W : Type) (_ : Finite W) (R : SimpleGraph W) (N : Fin 2 → Fin 2 → Set W),
      (attachLadder R N 3).HasTreewidthAtMost 3 ∧ ¬ (attachLadder R N 3).HasTreewidthAtMost 2 ∧
        (attachLadder R N 4).HasTreewidthAtMost 4 ∧ ¬ (attachLadder R N 4).HasTreewidthAtMost 3) ∧
    -- Item 4 (minimal forbidden minors).
    (∀ (t : ℕ) (G : FinGraph.{0}), ¬ G.G.HasTreewidthAtMost t →
      (∀ H : FinGraph.{0}, IsMinor H G → ¬ IsMinor G H → H.G.HasTreewidthAtMost t) →
      ∀ l, 4 < l → ¬ G.G.ContainsLadder l)

open Domains.Biology.Phylogenetics.DisplayGraph
  MathlibExt.Biology.Phylogenetics.UnrootedTreeCount in
/-- **Reductions that preserve the treewidth of display graphs.** Let $T_1$ and $T_2$ be unrooted
binary phylogenetic trees, both on a set $X$ of at least $4$ taxa, and let them be distinct: no
isomorphism of $T_1$ onto $T_2$ maps the leaf of each taxon to the leaf of the same taxon
(`UnrootedBinaryTree.Iso`). Their display graph $D(T_1, T_2)$ is the union of the two trees in
which, for every taxon, the two leaves labelled by it are identified (`displayGraph`). Write
$\mathrm{tw}$ for the treewidth.

1. Apply cherry reductions and common chain reductions (`ReductionStep`) as long as either
   applies; the subtree reduction is the cherry reduction applied until it no longer applies. The
   cherry reduction deletes, for two taxa whose leaves have a common parent in both trees, both
   leaves, and labels the common parent in each tree by a new taxon. The common chain reduction
   keeps, of a sequence of at least five taxa that is a chain of both trees (`IsLeafChain`), only
   the first two and the last two, and suppresses the vertices left with degree $2$. For every
   pair $(T_1', T_2')$ that the reductions reach from $(T_1, T_2)$ and to which neither applies
   (`IsReducedPair`), $\mathrm{tw}(D(T_1', T_2')) = \mathrm{tw}(D(T_1, T_2))$.
2. Four taxa cannot be replaced by three: for some such trees $T_1 \ne T_2$ with a common chain
   of four taxa, deleting one taxon of the chain from both trees lowers the display graph's
   treewidth from $4$ to $3$.

Here $\mathrm{tw}(G) \le m$ is `HasTreewidthAtMost G m`, deleting taxa from a tree is taking the
subtree spanned by the leaves of the other taxa with its degree-two vertices suppressed
(`IsSuppressedSpan`), and the pairs of trees reached by the reductions may have fewer taxa than
$X$.

Source: [S. Chaplick, S. Kelk, R. Meuwese, M. Mihalák and G. Stamoulis, *Snakes and ladders: a
treewidth story* (Theorem 4, p. 19, for both items, with the subtree and common chain reductions
of Section 5.1, pp. 18–19, and Fig. 9, p. 21, for item 2)][chaplick2024snakes]
(not read; unverified). -/
theorem_wanted displayGraph_reductions_preserve_treewidth :
    -- Item 1 (the source's Theorem 4, first sentence).
    (∀ (X : Type) (T₁ T₂ : UnrootedBinaryTree X), 4 ≤ Nat.card X → ¬ T₁.Iso T₂ →
      ∀ q : TreePair, Relation.ReflTransGen ReductionStep ⟨X, T₁, T₂⟩ q →
        IsReducedPair q.2.1 q.2.2 →
        ∀ m, (displayGraph q.2.1 q.2.2).HasTreewidthAtMost m ↔
          (displayGraph T₁ T₂).HasTreewidthAtMost m) ∧
    -- Item 2 (the source's Theorem 4, last sentence, and Fig. 9).
    (∃ (X : Type) (T₁ T₂ : UnrootedBinaryTree X) (ℓ : Fin 4 → X) (i : Fin 4) (X' : Type)
      (T₁' T₂' : UnrootedBinaryTree X') (e : X' ≃ {z : X // z ≠ ℓ i}),
      4 ≤ Nat.card X ∧ ¬ T₁.Iso T₂ ∧ IsLeafChain T₁ ℓ ∧ IsLeafChain T₂ ℓ ∧
        IsSuppressedSpan T₁ T₁' (fun x' => T₁.label (e x').1) ∧
        IsSuppressedSpan T₂ T₂' (fun x' => T₂.label (e x').1) ∧
        (displayGraph T₁ T₂).HasTreewidthAtMost 4 ∧ ¬ (displayGraph T₁ T₂).HasTreewidthAtMost 3 ∧
        (displayGraph T₁' T₂').HasTreewidthAtMost 3 ∧
        ¬ (displayGraph T₁' T₂').HasTreewidthAtMost 2)

end WantedExt.Combinatorics.LadderTreewidthWanted
