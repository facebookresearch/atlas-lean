/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.MinimalCollessTreesDefs
public import Mathlib.Order.Lattice.Nat
public import MathlibExt.Combinatorics.Enumerative.CollessIndex

/-!
# Characterization of minimal Colless trees (wanted statement)

A rooted binary tree with `n` leaves is a minimal Colless tree when its Colless index is the
least possible on `n` leaves. The target statement characterizes these trees by the leaf counts
of the two subtrees below each internal vertex: a split `(n_a, n_b)` of `n` is admissible when
the two minima on `n_a` and `n_b` leaves, plus the root's balance value `n_a - n_b`, give the
minimum on `n` leaves.

The trees are the unordered trees `RootedBinaryTree` of
`library/MathlibExt/Combinatorics/Enumerative/RootedBinaryTreeCount.lean`, with their drawings
`PlaneTree.On`, and the Colless index is `collessIndex` of
`library/MathlibExt/Combinatorics/Enumerative/CollessIndex.lean`. As in `minimum_collessIndex`
(`library/Domains/Biology/Phylogenetics/MinimumCollessIndex.lean`), the minimum is a function
`c` with `c n` the infimum of the Colless indices of the trees on the leaves `0, …, n - 1`; a
tree on a leaf set `X` is minimal when its index is `c X.card`, the index being independent of
the labels (`collessIndex_relabel`). The vertices of a drawing enter through its pending
subtrees, `pendingSubtrees` of `library/Domains/Biology/Phylogenetics/MinimalCollessTreesDefs.lean`.

## References

* [T. M. Coronado, M. Fischer, L. Herbst, F. Rosselló and K. Wicke, *On the minimum value of the
  Colless index and the bifurcating trees that achieve it* (Eqn. (1), Proposition 1, Corollary 1
  and Remark 1; numbering as in the arXiv version 1907.05064v2)][coronado2020minimum]
  (not read; unverified)
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.MinimalCollessTreesWanted

open MathlibExt.Biology.Phylogenetics.TreeCount
open Domains.Biology.Phylogenetics.MinimalCollessTrees

-- Item 1 is the recurrence of `minimum_collessIndex`, and item 4 follows from its rules `c 1 = 0`
-- and `c (2 * n) = 2 * c n` with `RootedBinaryTree.collessIndex_eq_zero_iff` and
-- `PlaneTree.AllLeavesAtDepth.card_leaves`.
/-- **Characterization of minimal Colless trees.** For $n \ge 1$ let $c_n$ be the minimum Colless
index of a rooted binary tree with $n$ leaves; a tree with $n$ leaves is a *minimal Colless tree*
when its Colless index is $c_n$. For $n \ge 2$, a pair $(n_a, n_b)$ of natural numbers is an
*admissible root split* of $n$, written $(n_a, n_b) \in QB(n)$, when $n_a \ge n_b \ge 1$,
$n_a + n_b = n$ and $c_{n_a} + c_{n_b} + n_a - n_b = c_n$. Write $\kappa(v)$ for the number of
leaves below a vertex $v$. The repository page states that:

1. for every $n \ge 2$, $(\lceil n/2 \rceil, \lfloor n/2 \rfloor) \in QB(n)$, so $QB(n)$ is
   nonempty;
2. a tree $T$ with $n \ge 2$ leaves, whose two root subtrees $T_a$ and $T_b$ have $n_a$ and $n_b$
   leaves with $n_a \ge n_b$, is a minimal Colless tree if and only if $T_a$ and $T_b$ are minimal
   Colless trees and $(n_a, n_b) \in QB(n)$;
3. a tree $T$ with $n \ge 2$ leaves is a minimal Colless tree if and only if, at every internal
   vertex $v$ of $T$ with children $v_1$ and $v_2$ ordered so that $\kappa(v_1) \ge \kappa(v_2)$,
   $(\kappa(v_1), \kappa(v_2)) \in QB(\kappa(v))$;
4. if $n = 2^k$, a tree with $n$ leaves is a minimal Colless tree if and only if all its leaves
   have depth $k$, so the fully symmetric tree shape is the only minimal Colless tree shape;
5. every rooted subtree of a minimal Colless tree is a minimal Colless tree.

In the Lean statement, $c_n$ is the least Colless index of a tree on the leaves
$0, \dots, n - 1$, and a tree on a leaf set $X$ is compared with $c_{|X|}$. The conditions
$n_a + n_b = n$ and $n_a \ge n_b \ge 1$ of $QB$ hold by construction in items 1 to 3, which write
only its equation. In items 3 and 5 the tree is given by a planar drawing: its internal vertices,
with their two children, are the pending subtrees of the drawing that are not leaves, and its
rooted subtrees are all of its pending subtrees. This encoding is introduced here.

Source: as stated on the repository page `characterization-of-minimal-colless-trees.md` in the
folder `tree-balance-indices/` of `graph/roadmap/Biology/phylogenetics/tree-shape-and-balance/`,
which credits [T. M. Coronado, M. Fischer, L. Herbst, F. Rosselló and K. Wicke, *On the minimum
value of the Colless index and the bifurcating trees that achieve it*][coronado2020minimum]
(Eqn. (1), Proposition 1, Corollary 1 and Remark 1; numbering as in the arXiv version
1907.05064v2) (not read; unverified). -/
theorem_wanted minimalColless_characterization {α : Type*} (c : ℕ → ℕ)
    (hc : ∀ n, c n = sInf (Set.range (RootedBinaryTree.collessIndex (X := Finset.range n)))) :
    (∀ n, 2 ≤ n → c ((n + 1) / 2) + c (n / 2) + ((n + 1) / 2 - n / 2) = c n) ∧
    (∀ {X Y : Finset α} (h : Disjoint X Y) (l : RootedBinaryTree X) (r : RootedBinaryTree Y),
      2 ≤ X.card + Y.card → Y.card ≤ X.card →
      ((RootedBinaryTree.join h l r).collessIndex = c (X.card + Y.card) ↔
        l.collessIndex = c X.card ∧ r.collessIndex = c Y.card ∧
          c X.card + c Y.card + (X.card - Y.card) = c (X.card + Y.card))) ∧
    (∀ {X : Finset α} (s : PlaneTree.On X), 2 ≤ X.card →
      (RootedBinaryTree.collessIndex (X := X) ⟦s⟧ = c X.card ↔
        ∀ l r : PlaneTree α, PlaneTree.node l r ∈ pendingSubtrees s.val →
          c (max l.leaves.card r.leaves.card) + c (min l.leaves.card r.leaves.card) +
              (max l.leaves.card r.leaves.card - min l.leaves.card r.leaves.card) =
            c (l.leaves.card + r.leaves.card))) ∧
    (∀ {X : Finset α} (t : RootedBinaryTree X) (k : ℕ), X.card = 2 ^ k →
      (t.collessIndex = c X.card ↔ t.AllLeavesAtDepth k)) ∧
    (∀ {X : Finset α} (s : PlaneTree.On X), RootedBinaryTree.collessIndex (X := X) ⟦s⟧ = c X.card →
      ∀ u ∈ pendingSubtrees s.val, u.collessIndex = c u.leaves.card)

end WantedExt.Biology.MinimalCollessTreesWanted
