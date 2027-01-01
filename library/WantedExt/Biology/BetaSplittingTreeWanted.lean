/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.BetaSplittingTree
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Tree probabilities of the Beta-splitting evolutionary model

In the Beta-splitting model of Sainudiin and Veber, the organizing map
(`Domains.Biology.Phylogenetics.BetaSplittingTree.organize`) runs on i.i.d. uniform numbers
$U_i$ and i.i.d. $\mathrm{Beta}(\alpha + 1, \beta + 1)$ split proportions $B_i$. This file states
the probability of each ranked planar binary tree with $n$ leaves (`ranked_tree_probability`) and
of each planar binary tree with $n$ leaves once the ranking is forgotten
(`planar_tree_probability`).

## References

* [R. Sainudiin and A. Veber, *A Beta-splitting model for evolutionary trees*
  (Theorem 1, Lemma 1)][sainudiin2016beta]
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.BetaSplittingTree

open MeasureTheory ProbabilityTheory

/-- **Probability of a ranked planar tree in the Beta-splitting model.** Fix $\alpha, \beta > -1$.
On a probability space, let $B_1, B_2, \dots$ be i.i.d. with the $\mathrm{Beta}(\alpha + 1,
\beta + 1)$ distribution, whose density on $(0, 1)$ is proportional to $x^\alpha (1 - x)^\beta$,
and let $U_1, U_2, \dots$ be i.i.d. uniform on $[0, 1]$, the sequence $(U_i)$ being independent
of the sequence $(B_i)$. The hypotheses also cover $U_0$ and $B_0$, which are not used. The
organizing map (`organize`) grows a tree from the root, which carries the interval $[0, 1]$: at
step $i = 1, \dots, n - 1$, the leaf whose interval $[a, b]$ contains $U_i$ becomes the internal
node with label $i$, with a left leaf carrying $[a, a + (b - a) B_i]$ and a right leaf carrying
$[a + (b - a) B_i, b]$; a tie goes to the leftmost such leaf.

Let $\tau$ be a ranked planar binary tree with $n$ leaves (`IsRanked`: its $n - 1$ internal nodes
carry the labels $1, \dots, n - 1$, increasing along every path from the root), and for its
internal node $i$ let $n_i^L$ and $n_i^R$ be the numbers of internal nodes in the left and in the
right subtree of $i$ (`subtreeSizes`). Then the tree built in $n - 1$ steps equals $\tau$ with
probability

$$\prod_{i=1}^{n-1} \frac{B(n_i^L + \alpha + 1, n_i^R + \beta + 1)}{B(\alpha + 1, \beta + 1)},$$

where $B(x, y) = \Gamma(x) \Gamma(y) / \Gamma(x + y) = \int_0^1 b^{x - 1} (1 - b)^{y - 1} \, db$,
for $x, y > 0$, is the Beta function (`ProbabilityTheory.beta`).

Source: [R. Sainudiin and A. Veber, *A Beta-splitting model for evolutionary trees*
(§2.1, §2.2, Theorem 1)][sainudiin2016beta]. -/
theorem_wanted ranked_tree_probability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (U : ℕ → Ω → unitInterval) (B : ℕ → Ω → ℝ)
    (hU : iIndepFun U P) (hUlaw : ∀ i, HasLaw (U i) volume P)
    (hB : iIndepFun B P) (hBlaw : ∀ i, HasLaw (B i) (betaMeasure (α + 1) (β + 1)) P)
    (hUB : IndepFun (fun ω i => U i ω) (fun ω i => B i ω) P)
    (n : ℕ) (τ : BinaryTree ℕ) (hτ : IsRanked τ) (hn : τ.numLeaves = n) :
    P.real {ω | organize (fun i => (U i ω : ℝ)) (fun i => B i ω) (n - 1) = τ} =
      ((subtreeSizes τ).map fun p =>
        beta (p.1 + α + 1) (p.2 + β + 1) / beta (α + 1) (β + 1)).prod

/-- **Probability of a planar tree in the Beta-splitting model.** Fix $\alpha, \beta > -1$.
On a probability space, let $B_1, B_2, \dots$ be i.i.d. $\mathrm{Beta}(\alpha + 1, \beta + 1)$
and $U_1, U_2, \dots$ i.i.d. uniform on $[0, 1]$, the two sequences independent; the hypotheses
also cover $U_0$ and $B_0$, which are not used. The organizing map (`organize`) grows a tree from
the root, which carries the interval $[0, 1]$: at step $i = 1, \dots, n - 1$, the leaf whose
interval $[a, b]$ contains $U_i$ becomes the internal node with label $i$, with a left leaf
carrying $[a, a + (b - a) B_i]$ and a right leaf carrying $[a + (b - a) B_i, b]$; a tie goes to the
leftmost such leaf. Forget the labels of the tree built in $n - 1$ steps. Let $\mathbf{t}$ be a
planar binary tree with $n$ leaves and internal node set $\mathcal{I}(\mathbf{t})$, and for
$i \in \mathcal{I}(\mathbf{t})$ let $n_i^L$ and $n_i^R$ be the numbers of internal nodes in the
left and in the right subtree of $i$ (`subtreeSizes`). Then the unlabelled tree equals
$\mathbf{t}$ with probability

$$(n - 1)! \prod_{i \in \mathcal{I}(\mathbf{t})}
\frac{B(n_i^L + \alpha + 1, n_i^R + \beta + 1)}{(n_i^L + n_i^R + 1) \, B(\alpha + 1, \beta + 1)},$$

where $B(x, y) = \Gamma(x) \Gamma(y) / \Gamma(x + y)$ is the Beta function
(`ProbabilityTheory.beta`).

Source: [R. Sainudiin and A. Veber, *A Beta-splitting model for evolutionary trees*
(§4.1, Lemma 1)][sainudiin2016beta]. -/
theorem_wanted planar_tree_probability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (U : ℕ → Ω → unitInterval) (B : ℕ → Ω → ℝ)
    (hU : iIndepFun U P) (hUlaw : ∀ i, HasLaw (U i) volume P)
    (hB : iIndepFun B P) (hBlaw : ∀ i, HasLaw (B i) (betaMeasure (α + 1) (β + 1)) P)
    (hUB : IndepFun (fun ω i => U i ω) (fun ω i => B i ω) P)
    (n : ℕ) (t : BinaryTree Unit) (hn : t.numLeaves = n) :
    P.real {ω | (organize (fun i => (U i ω : ℝ)) (fun i => B i ω) (n - 1)).map
        (fun _ => ()) = t} =
      (n - 1).factorial * ((subtreeSizes t).map fun p =>
        beta (p.1 + α + 1) (p.2 + β + 1) / ((p.1 + p.2 + 1) * beta (α + 1) (β + 1))).prod

end Domains.Biology.Phylogenetics.BetaSplittingTree
