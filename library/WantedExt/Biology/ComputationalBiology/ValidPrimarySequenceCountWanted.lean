/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.ValidPlaneTrees
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Counting primary sequences that admit a valid plane tree

Black, Drellich and Tymoczko count the words of length $2n$ over a complementary alphabet with
$2m$ letters that admit a valid plane tree: their number is a sum over the compositions of $n$
(Theorem 5.2), and for a fixed alphabet their proportion among all $(2m)^{2n}$ words tends to $0$
as $n$ grows (Theorem 5.3). They also show that a word with a positive number of valid plane trees
other than the Catalan number $C_n$ has at most $C_{n-1}$ of them (Proposition 4.3), count the
words with exactly $C_{n-1}$ valid plane trees (Corollary 4.5), and show that over one
complementary pair exactly $2n$ words have a unique valid plane tree (Proposition 4.6).

The complementary alphabet, the edge sets of plane trees and the set $\mathcal V(P)$ of $P$-valid
plane trees are those of `Domains.Biology.ComputationalBiology.ValidPlaneTrees`.

## Main statements

* `count_validPrimarySequences_and_validTrees_gap`: the five results above, for $m \ge 1$ and
  $n \ge 1$, with the count of words with exactly $C_{n-1}$ valid plane trees for $n \ge 3$.

## Implementation notes

A word of length $2n$ is a map `w : Fin (2 * n) → α`. The words `P : ℕ → α` of
`Domains.Biology.ComputationalBiology.ValidPlaneTrees` are read on their letters
`P 1, …, P (2 * n)`: every pair `(i, j)` of an edge set `S` with `IsPlaneTree n S` has
`1 ≤ i < j ≤ 2 * n`. So `w` is matched with the sequences `P` such that `P (i + 1) = w i` for every
`i : Fin (2 * n)`, and a word is counted when every such `P` has the required valid plane trees;
the alphabet is nonempty, so such sequences exist. Numbers of trees are the `Set.ncard` of
`validTrees A P n`. The count of words with exactly $C_1$ valid plane trees for $n = 2$ is proved in
`Domains.Biology.ComputationalBiology.ValidPrimarySequenceCount`.

## References

* [F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: Combinatorial models for RNA
  secondary structures with Watson-Crick base pairs* (Sections 4 and 5)][black2017validplanetrees]
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.ValidPrimarySequenceCountWanted

open Domains.Biology.ComputationalBiology.ValidPlaneTrees Filter Topology

/-- **Counting valid primary sequences and their valid plane trees.** Let $m \ge 1$, let $\alpha$
be a finite set of $2m$ letters with a complementary alphabet $\mathcal A$ on it, that is, an
involution $B \mapsto \bar B$ of $\alpha$ without fixed points, and let $C_r$ be the $r$-th
Catalan number. For $n \in \mathbb N$ and a sequence $P : \mathbb N \to \alpha$ with letters
$p_k = P(k)$, let $\mathcal V(P)$ be the set of $P$-valid plane trees with $n$ edges
(`validTrees A P n`): the noncrossing perfect matchings of $\{1, \dots, 2n\}$, as sets of pairs
$(i, j)$ with $i < j$, in which every pair has $p_j = \bar p_i$. A word of length $2n$ is a map $w$
from $\{0, \dots, 2n - 1\}$ to $\alpha$, and $P$ extends $w$ when $p_{i+1} = w_i$ for
$0 \le i < 2n$. Let $\mathcal P(n, m)$ be the set of words $w$ of length $2n$ such that
$\mathcal V(P)$ is nonempty for every $P$ extending $w$. Then:

(1) for every $n \ge 1$,

$$
|\mathcal P(n, m)| = \sum_{\lambda = (\lambda_1, \dots, \lambda_k)} (2m)^k (2m - 1)^{n - k}
\prod_{i=1}^k C_{\lambda_i - 1},
$$

where $\lambda$ runs over the compositions of $n$ (the sequences of positive integers with sum
$n$) and $k$ is the number of parts of $\lambda$;

(2) $|\mathcal P(n, m)| / (2m)^{2n} \to 0$ as $n \to \infty$, where $(2m)^{2n}$ is the number of
words of length $2n$;

(3) for every $n \ge 1$ and every sequence $P : \mathbb N \to \alpha$, if $|\mathcal V(P)|$ is
positive and differs from $C_n$, then $|\mathcal V(P)| \le C_{n-1}$; for $n \ge 3$ the number of
words $w$ of length $2n$ such that $|\mathcal V(P)| = C_{n-1}$ for every $P$ extending $w$ is
$4m(2m - 1)n$; and if $m = 1$, then for every $n \ge 1$ the number of words $w$ of length $2n$
such that $|\mathcal V(P)| = 1$ for every $P$ extending $w$ is $2n$.

Source: [F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: Combinatorial models for RNA
secondary structures with Watson-Crick base pairs* (Theorems 5.2 and 5.3, Proposition 4.3,
Corollary 4.5 and Proposition 4.6)][black2017validplanetrees], where Corollary 4.5 gives the number
of words with exactly $C_{n-1}$ valid plane trees as $2m(2m - 1)(2n)$, with no range on $n$. -/
public theorem_wanted count_validPrimarySequences_and_validTrees_gap {α : Type*} [Finite α]
    (A : ComplementaryAlphabet α) (m : ℕ) (hα : Nat.card α = 2 * m) (hm : 0 < m) :
    (∀ n : ℕ, 1 ≤ n →
      {w : Fin (2 * n) → α | ∀ P : ℕ → α, (∀ i : Fin (2 * n), P ((i : ℕ) + 1) = w i) →
          (validTrees A P n).Nonempty}.ncard =
        ∑ c : Composition n, (2 * m) ^ c.length * (2 * m - 1) ^ (n - c.length) *
          ∏ i, catalan (c.blocksFun i - 1)) ∧
    Tendsto (fun n : ℕ =>
        ({w : Fin (2 * n) → α | ∀ P : ℕ → α, (∀ i : Fin (2 * n), P ((i : ℕ) + 1) = w i) →
          (validTrees A P n).Nonempty}.ncard : ℝ) / (2 * m : ℝ) ^ (2 * n))
      atTop (𝓝 0) ∧
    (∀ (n : ℕ) (P : ℕ → α), 1 ≤ n → 0 < (validTrees A P n).ncard →
      (validTrees A P n).ncard ≠ catalan n → (validTrees A P n).ncard ≤ catalan (n - 1)) ∧
    (∀ n : ℕ, 3 ≤ n →
      {w : Fin (2 * n) → α | ∀ P : ℕ → α, (∀ i : Fin (2 * n), P ((i : ℕ) + 1) = w i) →
          (validTrees A P n).ncard = catalan (n - 1)}.ncard = 4 * m * (2 * m - 1) * n) ∧
    (m = 1 → ∀ n : ℕ, 1 ≤ n →
      {w : Fin (2 * n) → α | ∀ P : ℕ → α, (∀ i : Fin (2 * n), P ((i : ℕ) + 1) = w i) →
          (validTrees A P n).ncard = 1}.ncard = 2 * n)

end WantedExt.Biology.ComputationalBiology.ValidPrimarySequenceCountWanted
