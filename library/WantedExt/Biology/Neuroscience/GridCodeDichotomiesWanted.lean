/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.GridCodeDichotomies
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.Enumerative.Stirling

/-!
# Counting realizable dichotomies of a two-module grid code

Two results stated by Yim, Sadun, Fiete and Taillefumier about the realizable dichotomies
(`Domains.Biology.Neuroscience.GridCodeDichotomies.realizableDichotomies ![a, b]`) of the
grid-like patterns of two modules with periods `a` and `b`:

* their number is `∑ k ∈ range (min a b + 1), (k !) ^ 2 * S(a + 1, k + 1) * S(b + 1, k + 1)`,
  where `S(n, k)` (`Nat.stirlingSecond`) counts the partitions of an `n`-element set into `k`
  non-empty blocks (Appendix 2, Proposition 8, Eq. (47));
* on the diagonal `a = b = n`, that number times `(2 log 2) ^ (2 n) / (2 n)!` tends to
  `1 / (log 2 * sqrt (1 - log 2))` (Appendix 2, Eq. (62)).

The identity between that sum and the poly-Bernoulli number `MetaMathlibExt.polyBernoulli b (-a)`
is `MetaMathlibExt.polyBernoulli_neg_eq_sum_stirlingSecond`. The weaker fact that the realizable
dichotomies form a vanishing fraction of all `2 ^ (n ^ 2)` sets of patterns is
`tendsto_ncard_realizableDichotomies_diagonal_div_two_pow` in
`Domains.Biology.Neuroscience.GridCodeDichotomies`.

## References

* M. Y. Yim, L. A. Sadun, I. R. Fiete and T. Taillefumier, *Place-cell capacity and volatility with
  grid-like inputs*, eLife 10 (2021), e62702, Appendix 2, Eqs. (47) and (62).
-/

public section

namespace WantedExt.Biology.Neuroscience.GridCodeDichotomiesWanted

open Domains.Biology.Neuroscience.GridCodeDichotomies Filter Topology

/-- **Counting theorem for two grid modules.** Let two grid modules have periods $a$ and $b$
(natural numbers), and let $C_{(a,b)}$ be the set of the $ab$ grid-like patterns: the vectors
$c \in \mathbb{R}^{a} \times \mathbb{R}^{b}$ whose entries lie in $\{0, 1\}$ and sum to one over the
cells of each of the two modules. A dichotomy $A \subseteq C_{(a,b)}$ is realizable when
$A = \{c \in C_{(a,b)} : w^{\mathsf T} c > \theta\}$ for some weights
$w \in \mathbb{R}^{a} \times \mathbb{R}^{b}$ and threshold $\theta \in \mathbb{R}$, where
$w^{\mathsf T} c$ is the sum of the products of corresponding entries of $w$ and $c$, with strict
inequality; the empty set and the whole of $C_{(a,b)}$ both count. The number $N_{a,b}$ of
realizable dichotomies is

$$N_{a,b} = \sum_{k=0}^{\min(a,b)} (k!)^2 \, S(a+1, k+1) \, S(b+1, k+1),$$

where $S(n, k)$ is the Stirling number of the second kind, the number of partitions of an
$n$-element set into $k$ non-empty blocks (with $S(0, 0) = 1$ and $S(n, 0) = 0$ for $n \ge 1$).

Source: M. Y. Yim, L. A. Sadun, I. R. Fiete and T. Taillefumier, *Place-cell capacity and volatility
with grid-like inputs*, eLife 10 (2021), e62702, Appendix 2, Proposition 8, Eq. (47), which states
it there for two modules with integer periods. -/
theorem_wanted ncard_realizableDichotomies_two_modules (a b : ℕ) :
    (realizableDichotomies ![a, b]).ncard =
      ∑ k ∈ Finset.range (min a b + 1),
        k.factorial ^ 2 * Nat.stirlingSecond (a + 1) (k + 1) * Nat.stirlingSecond (b + 1) (k + 1)

/-- **Growth of the two-module count on the diagonal.** For a natural number $n$, let two grid
modules both have period $n$, let $C_{(n,n)}$ be the set of the $n^2$ grid-like patterns (the
vectors $c \in \mathbb{R}^{n} \times \mathbb{R}^{n}$ whose entries lie in $\{0, 1\}$ and sum to one
over the cells of each of the two modules), and let $N_{n,n}$ count the realizable dichotomies of
$C_{(n,n)}$: the sets $\{c \in C_{(n,n)} : w^{\mathsf T} c > \theta\}$ for weights
$w \in \mathbb{R}^{n} \times \mathbb{R}^{n}$ and thresholds $\theta \in \mathbb{R}$, where
$w^{\mathsf T} c$ is the sum of the products of corresponding entries of $w$ and $c$, the empty set
and the whole of $C_{(n,n)}$ included. As $n \to \infty$,

$$N_{n,n} \, \frac{(2 \log 2)^{2n}}{(2n)!} \to \frac{1}{\log 2 \, \sqrt{1 - \log 2}},$$

where $\log$ is the natural logarithm.

Source: M. Y. Yim, L. A. Sadun, I. R. Fiete and T. Taillefumier, *Place-cell capacity and volatility
with grid-like inputs*, eLife 10 (2021), e62702, Appendix 2, Eq. (62). -/
theorem_wanted tendsto_ncard_realizableDichotomies_diagonal :
    Tendsto
      (fun n : ℕ => ((realizableDichotomies ![n, n]).ncard : ℝ) * (2 * Real.log 2) ^ (2 * n) /
        ((2 * n).factorial : ℝ))
      atTop (𝓝 (1 / (Real.log 2 * Real.sqrt (1 - Real.log 2))))

end WantedExt.Biology.Neuroscience.GridCodeDichotomiesWanted
