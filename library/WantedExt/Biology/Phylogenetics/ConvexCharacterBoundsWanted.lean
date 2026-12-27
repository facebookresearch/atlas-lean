/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.ConvexCharacters
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Extremal trees for counting convex characters with large states

For an unrooted binary phylogenetic tree $T$ on $n$ taxa, $g_k(T)$ is the number of convex
characters on $T$ all of whose states have at least $k$ taxa
(`Domains.Biology.Phylogenetics.ConvexCharacters.convexCharacterCount`). Kelk and Meuwese recall
that $g_1$ and $g_2$ are Fibonacci numbers that do not depend on the tree, show that caterpillars
maximize $g_k$, with a linear recursion in $n$, and that fully $k$-loaded trees minimize it, with
a Fibonacci number as the minimum. `convexCharacterCount_extremal_trees` states these results.

The source counts the tree with one taxon as a caterpillar, and $g_k$ vanishes on it for
$k \ge 2$, since its only character has a single state with one taxon. It has no counterpart among
the `UnrootedBinaryTree`s, which have at least two taxa, so the case $n = k + 1$ of the recursion,
whose last term is that tree, is stated without the term. Trees on $m$ taxa, in the recursion and
the asymptotic statements, are trees on the taxa `Fin m`.

## References

* [S. Kelk and R. Meuwese, *Sharp upper and lower bounds on a restricted class of convex
  characters*][kelk2021sharp]
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.ConvexCharacterBoundsWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Domains.Biology.Phylogenetics.ConvexCharacters
open scoped goldenRatio

/-- **Caterpillars maximize and fully loaded trees minimize $g_k$.** Let $X$ be a finite set of
$n$ taxa. A character on $X$ is a partition of $X$ into states; it is convex on an unrooted binary
phylogenetic tree $T$ on $X$ when the minimal subtrees of $T$ spanning the leaves of distinct
states have no vertex in common, and $g_k(T)$ is the number of convex characters on $T$ all of
whose states have at least $k$ taxa. A caterpillar is a tree with exactly two cherries (pairs of
taxa whose leaves are adjacent to a common vertex) or with at most three taxa. A tree is fully
$k$-loaded when its taxa split into blocks, each the whole set of taxa or the set of taxa on one
side of an edge, all with $k - 1$ taxa except at most one, which has $n \bmod (k-1)$ taxa. Write
$F_m$ for the Fibonacci numbers ($F_0 = 0$, $F_1 = 1$, $F_{m+2} = F_{m+1} + F_m$) and
$\varphi = (1 + \sqrt 5)/2$. The trees on $m$ taxa are the trees on the taxa $0, 1, \dots, m - 1$.

1. Every tree $T$ on $X$ has $g_1(T) = F_{2n-1}$ and $g_2(T) = F_{n-1}$.
2. For $k \ge 1$, every tree $T$ and every caterpillar $C$ on $X$ satisfy $g_k(T) \le g_k(C)$.
3. For $n > k \ge 2$, let $C$ be a caterpillar on $X$ and $C'$ a caterpillar on $n - 1$ taxa.
   Then $g_k(C) = g_k(C') + g_k(C'')$ for every caterpillar $C''$ on $n - k$ taxa, and
   $g_k(C) = g_k(C')$ when $n = k + 1$.
4. For $k \ge 2$ and every real $\alpha > 0$ with $\alpha^k - \alpha^{k-1} - 1 = 0$, the maximum of
   $g_k$ over the trees on $m$ taxa is $\Theta(\alpha^m)$: there are $c_1, c_2 > 0$ and $N$ such
   that for every $m \ge N$, every tree $T$ on $m$ taxa has $g_k(T) \le c_2 \alpha^m$ and some tree
   $T$ on $m$ taxa has $c_1 \alpha^m \le g_k(T)$.
5. For $n \ge k \ge 2$ and $j = \lceil n/(k-1) \rceil - 1$: every fully $k$-loaded tree $L$ on $X$
   has $g_k(L) \le g_k(T)$ for every tree $T$ on $X$, the least value of $g_k$ over the trees on
   $X$ is $F_j$, and $F_j = \lfloor \varphi^j / \sqrt 5 + 1/2 \rfloor$.
6. For $k \ge 2$, the minimum of $g_k$ over the trees on $m$ taxa is $\Theta(\varphi^{m/(k-1)})$:
   there are $c_1, c_2 > 0$ and $N$ such that for every $m \ge N$, every tree $T$ on $m$ taxa has
   $c_1 \varphi^{m/(k-1)} \le g_k(T)$ and some tree $T$ on $m$ taxa has
   $g_k(T) \le c_2 \varphi^{m/(k-1)}$.

Source: [S. Kelk and R. Meuwese, *Sharp upper and lower bounds on a restricted class of convex
characters* (§1, p. 1; §2, pp. 2–3; Observation 1; §3, p. 3; Lemma 4; Theorem 6; Corollary 7;
§4, p. 6; Theorem 14; Corollary 15)][kelk2021sharp], where the recursion of item 3 is stated for
$n > k \ge 2$ with the caterpillar on one taxon in its last term when $n = k + 1$, and the counts
of item 1 are recalled from earlier work. -/
theorem_wanted convexCharacterCount_extremal_trees (X : Type) [Fintype X] [DecidableEq X] :
    (∀ T : UnrootedBinaryTree X,
      convexCharacterCount 1 T = Nat.fib (2 * Fintype.card X - 1) ∧
        convexCharacterCount 2 T = Nat.fib (Fintype.card X - 1)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ T C : UnrootedBinaryTree X, IsCaterpillar C →
      convexCharacterCount k T ≤ convexCharacterCount k C) ∧
    (∀ k : ℕ, 2 ≤ k → k < Fintype.card X →
      ∀ (C : UnrootedBinaryTree X) (C' : UnrootedBinaryTree (Fin (Fintype.card X - 1))),
        IsCaterpillar C → IsCaterpillar C' →
          (∀ C'' : UnrootedBinaryTree (Fin (Fintype.card X - k)), IsCaterpillar C'' →
            convexCharacterCount k C = convexCharacterCount k C' + convexCharacterCount k C'') ∧
          (Fintype.card X = k + 1 → convexCharacterCount k C = convexCharacterCount k C')) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ α : ℝ, 0 < α → α ^ k - α ^ (k - 1) - 1 = 0 →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N : ℕ, ∀ m ≥ N,
        (∀ T : UnrootedBinaryTree (Fin m), (convexCharacterCount k T : ℝ) ≤ c₂ * α ^ m) ∧
        ∃ T : UnrootedBinaryTree (Fin m), c₁ * α ^ m ≤ convexCharacterCount k T) ∧
    (∀ k : ℕ, 2 ≤ k → k ≤ Fintype.card X →
      (∀ L T : UnrootedBinaryTree X, IsFullyLoaded k L →
        convexCharacterCount k L ≤ convexCharacterCount k T) ∧
      IsLeast (Set.range (convexCharacterCount (X := X) k))
        (Nat.fib (⌈(Fintype.card X : ℝ) / (k - 1)⌉₊ - 1)) ∧
      Nat.fib (⌈(Fintype.card X : ℝ) / (k - 1)⌉₊ - 1) =
        ⌊φ ^ (⌈(Fintype.card X : ℝ) / (k - 1)⌉₊ - 1) / √5 + 1 / 2⌋₊) ∧
    (∀ k : ℕ, 2 ≤ k → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N : ℕ, ∀ m ≥ N,
      (∀ T : UnrootedBinaryTree (Fin m),
        c₁ * φ ^ ((m : ℝ) / (k - 1)) ≤ convexCharacterCount k T) ∧
      ∃ T : UnrootedBinaryTree (Fin m),
        (convexCharacterCount k T : ℝ) ≤ c₂ * φ ^ ((m : ℝ) / (k - 1)))

end WantedExt.Biology.Phylogenetics.ConvexCharacterBoundsWanted
