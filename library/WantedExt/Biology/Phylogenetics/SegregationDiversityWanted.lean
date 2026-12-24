/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.FairProportionShapley
public import Domains.Biology.Phylogenetics.SegregationDiversity
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Even-subset determination of segregating sites and phylogenetic diversity

A statement-only request: for bi-allelic sites on a finite set of taxa, the segregation weights of
the sets of even cardinality determine those of all sets, through the tangent numbers, and the
symmetrized site-pattern weights of the patterns other than the empty set and the whole set are
recovered from them by a signed sum over supersets; split diversities, the segregation weights of
the halved split weights `Domains.Biology.Phylogenetics.FairProportionShapley.splitEqualShare`,
behave in the same way.

## Notes

The source states Theorems 2 and 4 for every set of taxa ([D. Bryant and S. Klaere, *The link
between segregation and phylogenetic diversity* (Theorem 2, p. 6; Theorem 4,
p. 7)][bryant2010segregation]); they are stated here for the nonempty proper sets.
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.SegregationDiversityWanted

open Domains.Biology.Phylogenetics.FairProportionShapley
open Domains.Biology.Phylogenetics.SegregationDiversity

/-- **Even-subset determination of segregating sites and phylogenetic diversity**

Let $X$ be a finite set of $n$ taxa. Let $p$ be a probability distribution on the site patterns:
$p_B \ge 0$ is the probability that a site has state $1$ exactly on $B \subseteq X$, and
$\sum_{B \subseteq X} p_B = 1$. Let $\tilde p_B = (p_B + p_{X \setminus B})/2$
(`symmetrizedWeight`), and let

$$s_A = \sum_{B \in \mathcal{S}_A} p_B$$

be the probability that a site is segregating over $A$ (`segregationWeight`), where
$\mathcal{S}_A$ is the set of patterns $B$ for which $A \cap B$ and $A \setminus B$ are nonempty
(`segregatingPatterns`). Let $\lambda$ be a real weight $\lambda(U|V)$ on each unordered pair
$\{U, V\}$ of subsets of $X$, so that $\lambda(B|X \setminus B)$ is the weight of the split of $X$
into $B$ and its complement, let $\tilde w_B = \lambda(B|X \setminus B)/2$ (`splitEqualShare`), and
let

$$\delta_A = \sum_{B \in \mathcal{S}_A} \tilde w_B$$

be the split diversity of $A$, the segregation weight of $A$ for the weights $\tilde w$. Let
$\mathbb{T}_k = \tanh^{(k)}(0)$ be the tangent numbers, so that
$\tanh x = \sum_{k \ge 0} \mathbb{T}_k x^k / k!$ near $0$. Then:

* for every $A \subseteq X$, $s_A = \sum_{B \in \mathcal{S}_A} \tilde p_B$, and $s_A = 0$ when
  $|A| \le 1$;
* for every $A \subseteq X$ of odd cardinality,
  $s_A = \sum_{B \subsetneq A,\ |B| \text{ even}} \mathbb{T}_{|A|-|B|}\, 2^{-(|A|-|B|)}\, s_B$, and
  the same identity holds for $\delta$;
* for every $B \subseteq X$ with $B \neq \emptyset$ and $B \neq X$,
  $\tilde p_B = \frac{1}{2} \sum_{A \supseteq B} (-1)^{|A|-|B|+1} s_A$ and
  $\tilde w_B = \frac{1}{2} \sum_{A \supseteq B} (-1)^{|A|-|B|+1} \delta_A$;
* the values on sets of even cardinality determine all values: a probability distribution $q$ on
  the patterns whose segregation probabilities agree with $s$ on every set of even cardinality has
  the segregation probabilities $s_A$ for every $A \subseteq X$, and real split weights whose split
  diversities agree with $\delta$ on every set of even cardinality have the split diversities
  $\delta_A$ for every $A \subseteq X$;
* as $q$ ranges over all probability distributions on the patterns, the vectors
  $(s_A)_{A \subseteq X}$ of segregation probabilities form a set whose affine span has dimension
  $2^{n-1} - 1$ (and $0$ when $n = 0$), while $2^n - n - 1$ sets $A \subseteq X$ have at least two
  elements.

Source: [D. Bryant and S. Klaere, *The link between segregation and phylogenetic diversity*
(§2, the site-pattern probabilities, equation (4) and the count of degrees of freedom, p. 4;
Theorem 1, part 2, equation (6), p. 4; the sentence before Theorem 2 and Theorem 2, equation (7),
p. 6; §3, equation (10), Theorem 3, part 2, equation (12), and Theorem 4, equation (13),
p. 7)][bryant2010segregation]. The source counts $2^{n-1} - 1$ degrees of freedom for the
symmetrized probabilities and says the segregation probabilities have the same (pp. 4 and 6). It
states the split-diversity results for nonnegative split weights (§3, p. 6); the statement here
takes arbitrary real split weights. Theorems 2 and 4 are stated there for every $B \subseteq X$;
they are stated here for $\emptyset \neq B \neq X$. -/
public theorem_wanted segregationWeight_even_subsets
    {X : Type*} [Fintype X] [DecidableEq X] (p : Finset X → ℝ) (hp : ∀ B, 0 ≤ p B)
    (hp1 : ∑ B, p B = 1) (lam : Sym2 (Finset X) → ℝ) :
    (∀ A, segregationWeight p A = ∑ B ∈ segregatingPatterns A, symmetrizedWeight p B) ∧
    (∀ A : Finset X, A.card ≤ 1 → segregationWeight p A = 0) ∧
    (∀ A : Finset X, Odd A.card →
      segregationWeight p A = ∑ B ∈ A.ssubsets with Even B.card,
        iteratedDeriv (A.card - B.card) Real.tanh 0 / 2 ^ (A.card - B.card) *
          segregationWeight p B) ∧
    (∀ A : Finset X, Odd A.card →
      segregationWeight (splitEqualShare lam) A = ∑ B ∈ A.ssubsets with Even B.card,
        iteratedDeriv (A.card - B.card) Real.tanh 0 / 2 ^ (A.card - B.card) *
          segregationWeight (splitEqualShare lam) B) ∧
    (∀ B : Finset X, B.Nonempty → B ≠ Finset.univ →
      symmetrizedWeight p B = 1 / 2 * ∑ A ∈ Finset.univ with B ⊆ A,
        (-1) ^ (A.card - B.card + 1) * segregationWeight p A) ∧
    (∀ B : Finset X, B.Nonempty → B ≠ Finset.univ →
      splitEqualShare lam B = 1 / 2 * ∑ A ∈ Finset.univ with B ⊆ A,
        (-1) ^ (A.card - B.card + 1) * segregationWeight (splitEqualShare lam) A) ∧
    (∀ q : Finset X → ℝ, (∀ B, 0 ≤ q B) → ∑ B, q B = 1 →
      (∀ A : Finset X, Even A.card → segregationWeight q A = segregationWeight p A) →
        ∀ A, segregationWeight q A = segregationWeight p A) ∧
    (∀ lam' : Sym2 (Finset X) → ℝ,
      (∀ A : Finset X, Even A.card →
        segregationWeight (splitEqualShare lam') A = segregationWeight (splitEqualShare lam) A) →
        ∀ A, segregationWeight (splitEqualShare lam') A =
          segregationWeight (splitEqualShare lam) A) ∧
    Module.finrank ℝ (vectorSpan ℝ {s | ∃ q : Finset X → ℝ, (∀ B, 0 ≤ q B) ∧ ∑ B, q B = 1 ∧
      segregationWeight q = s}) = 2 ^ (Fintype.card X - 1) - 1 ∧
    (Finset.univ.filter fun A : Finset X => 2 ≤ A.card).card =
      2 ^ Fintype.card X - Fintype.card X - 1

end WantedExt.Biology.Phylogenetics.SegregationDiversityWanted
