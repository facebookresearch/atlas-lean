/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.UnrootedSplitBalance

/-!
# Caterpillars maximize increasing split-size functionals

Fischer and Liebscher compare unrooted phylogenetic trees through the split-size functionals
`Φ_f` and, for binary trees, through the split size sequences `s(T)` of
`Domains.Biology.Phylogenetics.UnrootedSplitBalance`. `caterpillars_maximize_splitFunctional`
states five of their results: over all unrooted phylogenetic trees, binary caterpillars maximize
`Φ_f` for non-negative, non-decreasing `f`, and only they do for strictly increasing `f` with
`0 < f(2)`; `T ≺ T'` exactly when `Φ_f(T) ≤ Φ_f(T')` for every non-negative, non-decreasing `f`;
the caterpillar sequence `⌊(i + 3)/2⌋` dominates every split size sequence; every minimizer of
`Φ_f` over binary trees for strictly increasing, strictly concave `f` with `f(3) < 2 f(2)` is
semi-regular; and the largest split size lies between `⌈n/3⌉` and `⌊n/2⌋`.

## Implementation notes

The first item ranges over all unrooted phylogenetic trees, `UnrootedPhyloTree X` of
`Domains/Biology/ComputationalBiology/NoCommonMechanismParsimonyIsGreatestCharProbUnrooted.lean`
(leaves labelled bijectively by `X`, other vertices of degree at least three), through
`phyloNontrivialSplits`, `phyloSplitFunctional` and `IsBinaryCaterpillar`; the other items range
over the unrooted binary phylogenetic trees `UnrootedBinaryTree X`. The first four items assume
`n ≥ 6`, as the source does throughout; the fifth assumes `n ≥ 4`, as its Lemma 5 does.

Several parts are proved for binary trees in the model module: the second item
(`moreBalanced_iff_splitFunctional_le`), the second and third parts of the third item
(`splitSizeSeq_of_isCaterpillar` and `forall₂_splitSizeSeq_le_caterpillar`), the fifth item
(`exists_getLast_splitSizeSeq`), and the first part of the first item for binary trees
(`splitFunctional_le_of_isCaterpillar`). They are repeated here so that one declaration states
all five items; what remains open is the first item over all unrooted phylogenetic trees, that
caterpillars exist, and the fourth item.

In the fourth item `f` is given on `{2, …, ⌊n/2⌋}`, strictly concave there and with
`f(3) < 2 f(2)`. Strict concavity is read with the strict inequality, as the words of the source's
Theorem 4 and its proof (p. 12) use it.

## References

* M. Fischer and V. Liebscher, *On the Balance of Unrooted Trees*, arXiv:1510.07882v1 (2015),
  Theorem 1, p. 3; Theorem 2, p. 6; Theorem 3, p. 7; Theorem 4, p. 12; Lemma 5, p. 13.
-/

public section

namespace WantedExt.Biology.Phylogenetics.UnrootedSplitBalanceWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Domains.Biology.Phylogenetics.UnrootedSplitBalance
open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted (UnrootedPhyloTree)

/-- **Extremes of split-size functionals of unrooted trees** (Fischer and Liebscher). Let $X$ be
a finite set of $n$ taxa and let $m = \lfloor n/2 \rfloor$. An unrooted phylogenetic tree on $X$
is a finite tree whose leaves are labelled bijectively by $X$ and whose other vertices have degree
at least three; it is binary when all these other vertices have degree three. For a tree $T$, its
non-trivial splits are the bipartitions $A \mid (X \setminus A)$ of $X$ into the taxa on the two
sides of an edge of $T$ with both sides of at least two taxa; the size of a split is
$\lVert A \mid B \rVert = \min(|A|, |B|)$. For $f : \mathbb{N} \to \mathbb{R}$, $\Phi_f(T)$ is the
sum of $f(\lVert \sigma \rVert)$ over the non-trivial splits $\sigma$ of $T$, and, for binary $T$,
$s(T)$ lists the sizes of the non-trivial splits of $T$ in increasing order. Write $T \prec T'$
when $s(T)$ and $s(T')$ have the same length and $s(T)_i \le s(T')_i$ for every $i$. A caterpillar
is a binary tree with two leaves, labelled $x \ne y$, such that every vertex lies on the path
between these leaves or is adjacent to a vertex of that path. A binary tree is semi-regular when,
for any two distinct vertices $u \ne w$, any two distinct neighbours $a, b$ of $u$ farther from
$w$ than $u$, and any two distinct neighbours $c, e$ of $w$ farther from $u$ than $w$, the numbers
$x_1, x_2, x_3, x_4$ of taxa on the far sides of the edges $ua$, $ub$, $wc$, $we$ satisfy
$x_2 \le x_3$ or $x_4 \le x_1$ whenever $x_1 \le x_2$ and $x_3 \le x_4$. If $n \ge 6$, then:

1. Let $f \ge 0$ on $\{2, \dots, m\}$. If $f$ is non-decreasing there, every unrooted
   phylogenetic tree $T$ and every caterpillar $T_c$ satisfy $\Phi_f(T) \le \Phi_f(T_c)$. If $f$
   is strictly increasing there and $f(2) > 0$, every unrooted phylogenetic tree $T$ with
   $\Phi_f(T') \le \Phi_f(T)$ for all unrooted phylogenetic trees $T'$ is a caterpillar.
2. For all binary trees $T$ and $T'$, $T \prec T'$ if and only if $\Phi_f(T) \le \Phi_f(T')$ for
   every $f$ that is non-negative and non-decreasing on $\{2, \dots, m\}$.
3. There is a caterpillar; every caterpillar $T_c$ has $s(T_c)_i = \lfloor (i + 3)/2 \rfloor$ for
   $i = 1, \dots, n - 3$; and for every binary tree $T$, $s(T)$ has $n - 3$ terms with
   $s(T)_i \le \lfloor (i + 3)/2 \rfloor$ for every $i$.
4. Let $f$ be non-negative and strictly increasing on $\{2, \dots, m\}$, strictly concave there,
   that is, $f(k - 1) + f(k + 1) < 2 f(k)$ for $3 \le k \le m - 1$, and let $f(3) < 2 f(2)$. Then
   every binary tree $T$ with $\Phi_f(T) \le \Phi_f(T')$ for all binary trees $T'$ is
   semi-regular.

If $n \ge 4$, then:

5. For every binary tree $T$, $s(T)$ is not empty and its last term $t$ satisfies
   $\lceil n/3 \rceil \le t \le \lfloor n/2 \rfloor$, that is, $n \le 3t$ and $t \le m$.

Source: M. Fischer and V. Liebscher, *On the Balance of Unrooted Trees*, arXiv:1510.07882v1
(2015): §2, pp. 2–3, for the trees, splits, their sizes, $\Phi_f$ and the caterpillars, with an
explicit caterpillar on p. 3; Definition 1, p. 5, for $s(T)$; §4, p. 6, for $\prec$; display (4),
pp. 11–12, for semi-regular trees; Theorem 1, p. 3; Theorem 2, p. 6; Theorem 3, p. 7; Theorem 4,
p. 12; and Lemma 5, p. 13. Theorem 1 states its second part without the condition $f(2) > 0$.
Theorem 4 takes $f$ on $\{1, \dots, m\}$, where strict concavity at $k = 2$ reads
$f(1) + f(3) < 2 f(2)$; extending $f$ by $f(1) = 0$ turns the hypotheses of the fourth item into
those of the source. The conditions $f(2) > 0$ in the first item and $f(3) < 2 f(2)$ in the fourth
follow the ATLAS roadmap page *Caterpillars maximize increasing split-size functionals*. -/
public theorem_wanted caterpillars_maximize_splitFunctional (X : Type) [Fintype X]
    [DecidableEq X] (n : ℕ) (hX : Fintype.card X = n) :
    (6 ≤ n →
      -- 1. over all unrooted phylogenetic trees, binary caterpillars maximize `Φ_f`, and only
      -- they do for strictly increasing `f` with `0 < f 2`
      ((∀ f : ℕ → ℝ, (∀ k ∈ Set.Icc 2 (n / 2), 0 ≤ f k) → MonotoneOn f (Set.Icc 2 (n / 2)) →
          ∀ T Tc : UnrootedPhyloTree X, IsBinaryCaterpillar Tc →
            phyloSplitFunctional f T ≤ phyloSplitFunctional f Tc) ∧
        ∀ f : ℕ → ℝ, (∀ k ∈ Set.Icc 2 (n / 2), 0 ≤ f k) → StrictMonoOn f (Set.Icc 2 (n / 2)) →
          0 < f 2 → ∀ T : UnrootedPhyloTree X,
            (∀ T' : UnrootedPhyloTree X, phyloSplitFunctional f T' ≤ phyloSplitFunctional f T) →
              IsBinaryCaterpillar T) ∧
      -- 2. dominance of split size sequences is comparison of all non-decreasing `Φ_f`
      (∀ T T' : UnrootedBinaryTree X, MoreBalanced T T' ↔
        ∀ f : ℕ → ℝ, (∀ k ∈ Set.Icc 2 (n / 2), 0 ≤ f k) → MonotoneOn f (Set.Icc 2 (n / 2)) →
          splitFunctional f T ≤ splitFunctional f T') ∧
      -- 3. the caterpillar sequence is the largest split size sequence
      ((∃ T : UnrootedBinaryTree X, IsCaterpillar T) ∧
        (∀ T : UnrootedBinaryTree X, IsCaterpillar T →
          splitSizeSeq T = (List.range (n - 3)).map fun i => (i + 4) / 2) ∧
        ∀ T : UnrootedBinaryTree X,
          List.Forall₂ (· ≤ ·) (splitSizeSeq T) ((List.range (n - 3)).map fun i => (i + 4) / 2)) ∧
      -- 4. minimizers for strictly increasing, strictly concave `f` with `f 3 < 2 f 2` are
      -- semi-regular
      ∀ f : ℕ → ℝ, (∀ k ∈ Set.Icc 2 (n / 2), 0 ≤ f k) → StrictMonoOn f (Set.Icc 2 (n / 2)) →
        (∀ k, 3 ≤ k → k + 1 ≤ n / 2 → f (k - 1) + f (k + 1) < 2 * f k) → f 3 < 2 * f 2 →
          ∀ T : UnrootedBinaryTree X,
            (∀ T' : UnrootedBinaryTree X, splitFunctional f T ≤ splitFunctional f T') →
              IsSemiRegular T) ∧
    -- 5. for `n ≥ 4`, the largest split size lies between `⌈n/3⌉` and `⌊n/2⌋`
    (4 ≤ n → ∀ T : UnrootedBinaryTree X,
      ∃ t, (splitSizeSeq T).getLast? = some t ∧ n ≤ 3 * t ∧ t ≤ n / 2)

/-! ### Examples -/

-- The caterpillar sequence on six taxa is `(2, 2, 3)`, and on eight taxa `(2, 2, 3, 3, 4)`.
example : ((List.range (6 - 3)).map fun i => (i + 4) / 2) = [2, 2, 3] := by
  simp [List.range_succ]

example : ((List.range (8 - 3)).map fun i => (i + 4) / 2) = [2, 2, 3, 3, 4] := by
  simp [List.range_succ]

end WantedExt.Biology.Phylogenetics.UnrootedSplitBalanceWanted
