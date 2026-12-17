/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Fintype.Pi
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import MathlibExt.NumberTheory.ArithmeticFunction.CoprimalityDensityIndependentSet
public import MathlibExt.NumberTheory.ArithmeticFunction.CoprimalityIndicatorMultiplicativity
public import MathlibExt.NumberTheory.ArithmeticFunction.PairwiseNonCoprimeDensity
public import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuples
public import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesCoprimalityDensityEqVertexCoverProduct
public import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesExactlyCoprimePairsCountAsymp

/-!
# Tóth, k-tuples with pairwise non-coprime components — wishlist

Statement-only records for László Tóth's JIS 27 (2024) paper. A coprimality
graph on the vertex set `Fin k` is encoded by its edge set
`E : Finset (Fin k × Fin k)` with `e.1 < e.2` for every `e ∈ E`, matching the
paper's `E ⊆ V^{(2)} = {{i, j} : 1 ≤ i < j ≤ k}`. Sums over
`n₁, …, n_k ≤ x` are taken over `Fintype.piFinset (fun _ => Finset.Icc 1 N)`
for natural `N ≥ 2`; since `⌊x⌋^k = x^k + O(x^{k-1})`, this is equivalent to
the real-`x` statements.

Theorem 2 of the paper (Ushiroya's mean-value theorem) is already in
`MathlibExt/NumberTheory/ArithmeticFunction/WintnerMeanValueMultivariable.lean`.
The following results are proved in `MathlibExt/NumberTheory/ArithmeticFunction/`:

* `coprimalityDensity_eq_vertex_cover_product` in
  `TothPairwiseNonCoprimeTuplesCoprimalityDensityEqVertexCoverProduct.lean`;
* `exactly_coprime_pairs_count_asymp` in
  `TothPairwiseNonCoprimeTuplesExactlyCoprimePairsCountAsymp.lean`;
* `coprimalityDensity_eq_tsum_moebius_conv` in
  `TothPairwiseNonCoprimeTuplesCoprimalityDensityEqTsumMoebiusConv.lean`;
* `pairwise_non_coprime_density_eq_tsum_moebius_conv` in `PairwiseNonCoprimeDensity.lean`.

`MathlibExt/NumberTheory/ArithmeticFunction/EulerProductMeanValue.lean` assumes coordinatewise
multiplicativity. The Euler product under coprimality of coordinate products,
`euler_product_mean_value_of_coprime_prod`, is proved in
`MathlibExt/NumberTheory/ArithmeticFunction/CoprimeProductMeanValue.lean`.
-/

open Finset

namespace MetaMathlibExt

@[expose] public section

/-- **Asymptotic count of tuples coprime along the edges of a graph.** Let $k \ge 2$ and let $E$
be a set of pairs $(i, j)$ with $0 \le i < j < k$, the edge set of a graph $G$ on the vertices
$0, \dots, k-1$. Let $d_G$ be the maximum degree of $G$, that is, the largest number of pairs in
$E$ that contain a single vertex; let $\delta_G$ be the coprimality indicator and $A_G$ the
coprimality density of $G$. Then there is a real constant $C$ such that for every integer
$N \ge 2$,
$$\Bigl|\sum_{n \in \{1, \dots, N\}^k} \delta_G(n) - A_G N^k\Bigr| \le C N^{k-1} (\log N)^{d_G}.$$

Source: László Tóth, *On the Asymptotic Density of k-tuples of Positive
Integers with Pairwise Non-Coprime Components*, Journal of Integer Sequences 27
(2024), Article 24.8.5, Theorem 1 (`jis-2024-24.8.5-thm-1`). -/
public theorem_wanted coprimality_graph_count_asymp {k : ℕ} (hk : 2 ≤ k)
    (E : Finset (Fin k × Fin k)) (hE : ∀ e ∈ E, e.1 < e.2) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      |(∑ n ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N),
          (coprimalityIndicator E n : ℝ)) - coprimalityDensity E * (N : ℝ) ^ k|
        ≤ C * (N : ℝ) ^ (k - 1) *
          Real.log N ^ (univ.sup fun i : Fin k => (E.filter fun e => e.1 = i ∨ e.2 = i).card)

/-- **Inclusion–exclusion for at least $r$ coprime pairs.** Let $k \ge 2$ and $r \ge 1$, and let
$n = (n_1, \dots, n_k)$ be a tuple of natural numbers (zero allowed). Let $\beta'_r(n)$ be $1$ if
$\gcd(n_a, n_b) = 1$ for at least $r$ pairs $a < b$, and $0$ otherwise. For a set $E$ of pairs
$(a, b)$ with $1 \le a < b \le k$, let $\delta_E(n)$ be $1$ if $\gcd(n_a, n_b) = 1$ for every
$(a, b) \in E$, and $0$ otherwise. Then
$$\beta'_r(n) = \sum_{j=r}^{k(k-1)/2} (-1)^{j-r} \binom{j-1}{r-1} \sum_{|E| = j} \delta_E(n),$$
where the inner sum runs over all sets $E$ of exactly $j$ such pairs.

Source: László Tóth, *On the Asymptotic Density of k-tuples of Positive
Integers with Pairwise Non-Coprime Components*, Journal of Integer Sequences 27
(2024), Article 24.8.5, Lemma 6 (`jis-2024-24.8.5-lem-6`). -/
public theorem_wanted at_least_coprime_pairs_inclusion_exclusion {k : ℕ} (hk : 2 ≤ k)
    (r : ℕ) (hr : 1 ≤ r) (n : Fin k → ℕ) :
    (if r ≤ coprimePairCount n then 1 else 0 : ℤ) =
      ∑ j ∈ Icc r (k * (k - 1) / 2), (-1 : ℤ) ^ (j - r) * ((j - 1).choose (r - 1) : ℤ) *
        ∑ E ∈ (univ.filter fun e : Fin k × Fin k => e.1 < e.2).powersetCard j,
          (coprimalityIndicator E n : ℤ)

/-- **Dirichlet series of the coprimality indicator.** Let $k \ge 2$, let $E$ be a set of pairs
$(a, b)$ with $1 \le a < b \le k$, let $G$ be the graph on $\{1, \dots, k\}$ with edge set $E$, and
let $J$ be a vertex cover of $G$, that is, every edge of $E$ has an endpoint in $J$. Let
$\delta_G(n_1, \dots, n_k)$ be $1$ if $\gcd(n_a, n_b) = 1$ for every $(a, b) \in E$, and $0$
otherwise. For $L \subseteq J$ let $N(L)$ be the set of vertices adjacent to some vertex of $L$.
Then for all complex numbers $s_1, \dots, s_k$ with $\operatorname{Re} s_i > 1$ for every $i$,
$$\sum_{n_1, \dots, n_k \ge 1} \frac{\delta_G(n_1, \dots, n_k)}{n_1^{s_1} \cdots n_k^{s_k}} =
\zeta(s_1) \cdots \zeta(s_k) \prod_p \sum_{L} \prod_{\ell \in L} p^{-s_\ell}
\prod_{i \in (J \setminus L) \cup (N(L) \setminus J)} \left(1 - p^{-s_i}\right),$$
where $\zeta$ is the Riemann zeta function, the product runs over all primes $p$, and the sum over
all independent sets $L \subseteq J$ of $G$, that is, subsets of $J$ such that no edge of $E$ has
both endpoints in $L$.

Source: László Tóth, *On the Asymptotic Density of k-tuples of Positive
Integers with Pairwise Non-Coprime Components*, Journal of Integer Sequences 27
(2024), Article 24.8.5, Theorem 7 (`jis-2024-24.8.5-thm-7`). -/
public theorem_wanted coprimality_dirichlet_series_eq {k : ℕ} (hk : 2 ≤ k)
    (E : Finset (Fin k × Fin k)) (hE : ∀ e ∈ E, e.1 < e.2)
    (J : Finset (Fin k)) (hJ : ∀ e ∈ E, e.1 ∈ J ∨ e.2 ∈ J)
    (s : Fin k → ℂ) (hs : ∀ i, 1 < (s i).re) :
    ∑' n : Fin k → ℕ, (coprimalityIndicator E (fun i => n i + 1) : ℂ) /
        ∏ i, ((n i + 1 : ℕ) : ℂ) ^ s i =
      (∏ i, riemannZeta (s i)) *
        ∏' p : Nat.Primes, ∑ L ∈ J.powerset.filter (fun L => ∀ e ∈ E, ¬ (e.1 ∈ L ∧ e.2 ∈ L)),
          (∏ l ∈ L, ((p : ℕ) : ℂ) ^ (-s l)) *
            ∏ i ∈ (J \ L) ∪ ((univ.filter fun i => ∃ l ∈ L, (l, i) ∈ E ∨ (i, l) ∈ E) \ J),
              (1 - ((p : ℕ) : ℂ) ^ (-s i))

/-- **Prime-power Euler product for the coprimality density.** Let $k \ge 2$, let $E$ be a set of
pairs $(a, b)$ with $1 \le a < b \le k$, let $G$ be the graph on $\{1, \dots, k\}$ with edge set
$E$, and let $A_G$ be its coprimality density. For natural numbers $n_1, \dots, n_k$ let
$\delta_G(n_1, \dots, n_k)$ be $1$ if $\gcd(n_a, n_b) = 1$ for every $(a, b) \in E$, and $0$
otherwise. Then
$$A_G = \prod_p \left(1 - \frac{1}{p}\right)^k \sum_{\nu \in \mathbb{N}^k}
\frac{\delta_G(p^{\nu_1}, \dots, p^{\nu_k})}{p^{\nu_1 + \dots + \nu_k}},$$
the product running over all primes $p$ and the sum over all $k$-tuples $\nu$ of natural numbers
(zero allowed).

Source: László Tóth, *On the Asymptotic Density of k-tuples of Positive
Integers with Pairwise Non-Coprime Components*, Journal of Integer Sequences 27
(2024), Article 24.8.5, Theorem 9 (`jis-2024-24.8.5-thm-9`). -/
public theorem_wanted coprimalityDensity_eq_prime_power_product {k : ℕ} (hk : 2 ≤ k)
    (E : Finset (Fin k × Fin k)) (hE : ∀ e ∈ E, e.1 < e.2) :
    coprimalityDensity E =
      ∏' p : Nat.Primes, (1 - 1 / ((p : ℕ) : ℝ)) ^ k *
        ∑' ν : Fin k → ℕ, (coprimalityIndicator E (fun i => (p : ℕ) ^ ν i) : ℝ) /
          ((p : ℕ) : ℝ) ^ (∑ i, ν i)

/-- **Asymptotic count of $k$-tuples with at least $r$ coprime pairs.** Let $k \ge 2$ and
$r \ge 1$. For a set $E$ of pairs $(a, b)$ with $1 \le a < b \le k$, let $A_E$ be the coprimality
density of the graph on $\{1, \dots, k\}$ with edge set $E$, and put
$$C'_{k,r} = \sum_{j=r}^{k(k-1)/2} (-1)^{j-r} \binom{j-1}{r-1} \sum_{|E| = j} A_E,$$
where the inner sum runs over all sets $E$ of exactly $j$ such pairs. Then there is a real
constant $C$ such that for every integer $N \ge 2$, the number of tuples
$(n_1, \dots, n_k) \in \{1, \dots, N\}^k$ with $\gcd(n_a, n_b) = 1$ for at least $r$ pairs
$a < b$ differs from $C'_{k,r} N^k$ by at most $C N^{k-1} (\log N)^{k-1}$.

Source: László Tóth, *On the Asymptotic Density of k-tuples of Positive
Integers with Pairwise Non-Coprime Components*, Journal of Integer Sequences 27
(2024), Article 24.8.5, Theorem 11 (`jis-2024-24.8.5-thm-11`). -/
public theorem_wanted at_least_coprime_pairs_count_asymp {k : ℕ} (hk : 2 ≤ k) (r : ℕ)
    (hr : 1 ≤ r) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      |((Fintype.piFinset (fun _ : Fin k => Icc 1 N)).filter
            fun n => r ≤ coprimePairCount n).card -
          (∑ j ∈ Icc r (k * (k - 1) / 2), (-1 : ℝ) ^ (j - r) * ((j - 1).choose (r - 1) : ℝ) *
            ∑ E ∈ (univ.filter fun e : Fin k × Fin k => e.1 < e.2).powersetCard j,
              coprimalityDensity E) * (N : ℝ) ^ k|
        ≤ C * (N : ℝ) ^ (k - 1) * Real.log N ^ (k - 1)

end

end MetaMathlibExt
