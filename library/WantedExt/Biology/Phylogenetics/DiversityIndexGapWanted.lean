/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.DiversityIndexGap

/-!
# Maximum gap between phylogenetic diversity and summed diversity indices

A statement-only request: over all rooted binary trees on $n$ taxa with nonnegative edge lengths of
total length $m > 0$ and all sets $Y$ of $k$ taxa, the phylogenetic diversity of $Y$ exceeds the sum
of the Fair Proportion indices of its members by at most $m(1 - 1/(n - k + 1))$, and the sum of
their Equal Splits indices by at most $m(1 - 2^{-(n-k)})$, together with the trees and sets that
attain these bounds.

## Notes

The source states both results for $1 \le k \le n - 1$ (Theorem 4.1, p. 12; Theorem 4.2, p. 14);
they are stated here for $2 \le k \le n - 1$. For $k = n - 1$ the complement of $Y$ is a single
taxon, which `IsTaxonChain` counts as a chain whose first parent is a parent of it, as the proof of
Theorem 4.2 does (p. 17, through Lemma 4.3, p. 15).
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.DiversityIndexGapWanted

open WantedExt.Biology.PhylogeneticShapleyWanted
open Domains.Biology.Phylogenetics.DiversityIndexGap

/-- **Maximum gap between phylogenetic diversity and summed diversity indices**

Let $X$ be a finite set of $n$ taxa, let $k$ be an integer with $2 \le k \le n - 1$, and let
$m > 0$. Consider a rooted binary tree (`IsBinaryTree`) whose leaves are labelled bijectively by
$X$, with nonnegative edge lengths $\ell$ of total length (`totalLength`) $m$, and a set
$Y \subseteq X$ of $k$ taxa. Write $PD(Y)$ (`rootedPD`) for the total length of the edges below
which some taxon of $Y$ lies. For a taxon $x$ and an edge $e = (u, v)$ on the path from the root to
$x$, let $n(e)$ be the number of taxa below $v$, and let $\Pi(e, x)$ be the product of the numbers
of children of the vertices on the path from $v$ to $x$ other than $x$ itself, so that
$\Pi(e, x) = 1$ when $e$ is the edge into $x$. The Fair Proportion index (`fairProportion`) and the
Equal Splits index (`equalSplits`) of $x$ are $FP(x) = \sum_e \ell(e)/n(e)$ and
$ES(x) = \sum_e \ell(e)/\Pi(e, x)$, summed over the edges $e$ on the path from the root to $x$,
and $\Delta_\varphi(Y) = PD(Y) - \sum_{x \in Y} \varphi(x)$ (`diversityDifference`). Then:

* $\Delta_{FP}(Y) \le m\left(1 - \frac{1}{n - k + 1}\right)$, with equality if and only if some
  edge $e = (u, v)$ has length $\ell(e) = m$, every taxon outside $Y$ lies below $v$, and exactly
  one taxon of $Y$ lies below $v$;
* $\Delta_{ES}(Y) \le m\left(1 - \frac{1}{2^{n - k}}\right)$, with equality if and only if some
  edge $e = (u, v)$ has length $\ell(e) = m$, some taxon of $Y$ lies below $v$, and the
  $t = n - k$ taxa outside $Y$ form a chain with first parent $v$ (`IsTaxonChain`): they can be
  ordered $a_1, \dots, a_t$, with parents $p_1, \dots, p_t$, so that $p_t = v$ and, for
  $1 \le i < t$, $p_{i+1}$ is the parent of $p_i$, or $i = 1$ and $p_2 = p_1$; for $k = n - 1$
  this says that $v$ is the parent of the one taxon outside $Y$;
* both bounds are attained: for each of the two indices there are such a tree, lengths and set
  $Y$ with equality.

Source: M. Bordewich and C. Semple, "Quantifying the difference between phylogenetic diversity and
diversity indices", arXiv:2304.10725v1 (2023), Theorem 4.1 (p. 12) and Theorem 4.2 (pp. 14–15),
which are stated there for $1 \le k \le n - 1$ and are stated here for $2 \le k \le n - 1$, with
chains defined there to have at least two taxa (Section 2, p. 6). At $k = n - 1$, where the taxa
outside $Y$ are one taxon, the proof of Theorem 4.2 takes that taxon as the chain with first parent
$v$ (p. 17, through Lemma 4.3, p. 15; Figure 2(ii), p. 13), as `IsTaxonChain` does. -/
public theorem_wanted diversityDifference_fairProportion_equalSplits_max
    {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1)
    {m : ℝ} (hm : 0 < m) :
    (∀ (V : Type*) [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (root : V)
      (label : X ≃ ↥G.leaves) (length : V → V → ℝ), IsBinaryTree G root →
      (∀ u v, G.Adj u v → 0 ≤ length u v) → totalLength G length = m →
      ∀ Y : Finset X, Y.card = k →
        let lab : X → V := fun x => (label x).val
        (diversityDifference G lab length (fairProportion G lab length) Y ≤
            m * (1 - 1 / ((Fintype.card X - k : ℕ) + 1 : ℝ)) ∧
          (diversityDifference G lab length (fairProportion G lab length) Y =
              m * (1 - 1 / ((Fintype.card X - k : ℕ) + 1 : ℝ)) ↔
            ∃ u v, G.Adj u v ∧ length u v = m ∧ Yᶜ ⊆ descendantTaxa G lab v ∧
              (Y ∩ descendantTaxa G lab v).card = 1)) ∧
        (diversityDifference G lab length (equalSplits G lab length) Y ≤
            m * (1 - 1 / (2 : ℝ) ^ (Fintype.card X - k)) ∧
          (diversityDifference G lab length (equalSplits G lab length) Y =
              m * (1 - 1 / (2 : ℝ) ^ (Fintype.card X - k)) ↔
            ∃ u v, G.Adj u v ∧ length u v = m ∧ IsTaxonChain G lab Yᶜ v ∧
              (Y ∩ descendantTaxa G lab v).Nonempty))) ∧
    (∃ (V : Type) (_ : Fintype V) (G : Digraph V) (_ : DecidableRel G.Adj) (root : V)
      (label : X ≃ ↥G.leaves) (length : V → V → ℝ) (Y : Finset X),
      IsBinaryTree G root ∧ (∀ u v, G.Adj u v → 0 ≤ length u v) ∧ totalLength G length = m ∧
        Y.card = k ∧
        diversityDifference G (fun x => (label x).val) length
            (fairProportion G (fun x => (label x).val) length) Y =
          m * (1 - 1 / ((Fintype.card X - k : ℕ) + 1 : ℝ))) ∧
    ∃ (V : Type) (_ : Fintype V) (G : Digraph V) (_ : DecidableRel G.Adj) (root : V)
      (label : X ≃ ↥G.leaves) (length : V → V → ℝ) (Y : Finset X),
      IsBinaryTree G root ∧ (∀ u v, G.Adj u v → 0 ≤ length u v) ∧ totalLength G length = m ∧
        Y.card = k ∧
        diversityDifference G (fun x => (label x).val) length
            (equalSplits G (fun x => (label x).val) length) Y =
          m * (1 - 1 / (2 : ℝ) ^ (Fintype.card X - k))

end WantedExt.Biology.Phylogenetics.DiversityIndexGapWanted
