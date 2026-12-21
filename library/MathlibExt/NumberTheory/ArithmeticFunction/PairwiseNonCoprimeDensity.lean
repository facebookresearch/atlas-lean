/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesCoprimalityDensityEqTsumMoebiusConv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Möbius series for pairwise non-coprime tuples

Combine the convergent graph series by inclusion–exclusion, then use the formula for
exactly zero coprime pairs inside each finite divisor sum.
-/

open Finset

namespace MetaMathlibExt

/-- **The Möbius series for pairwise non-coprime tuples equals the inclusion–exclusion sum.**
Let $k \ge 2$. For a $k$-tuple $n = (n_1, \dots, n_k)$ of positive integers let $\beta(n) = 1$
if the number of coprime pairs of $n$ is $0$, that is, if $\gcd(n_i, n_j) \ne 1$ for all
$1 \le i < j \le k$, and $\beta(n) = 0$ otherwise. Let
$(\mu * \beta)(n) = \sum_{d_1 \mid n_1, \dots, d_k \mid n_k} \mu(d_1) \cdots \mu(d_k)\,
\beta(n_1/d_1, \dots, n_k/d_k)$, where $\mu$ is the Möbius function. Then
$$
\sum_{n} \frac{(\mu * \beta)(n)}{n_1 \cdots n_k}
  = \sum_{j=0}^{k(k-1)/2} (-1)^j \sum_{|E| = j} A_E,
$$
where the left sum runs over all $k$-tuples $n$ of positive integers, the inner sum on the right
runs over all sets $E$ of $j$ pairs $(i, i')$ with $1 \le i < i' \le k$, and $A_E$ is the
coprimality density of the graph on $\{1, \dots, k\}$ with edge set $E$.

In the source the common value is the density $C_k$ of pairwise non-coprime $k$-tuples. The
asymptotic count of such tuples is the case $r = 0$ of the count of $k$-tuples with exactly $r$
coprime pairs. The source hypothesis `_hk : 2 ≤ k` is retained in the signature, though the proof
no longer needs it now that `exactly_coprime_pairs_inclusion_exclusion` holds for all `k`.

Source: László Tóth, *On the Asymptotic Density of k-tuples of Positive
Integers with Pairwise Non-Coprime Components*, Journal of Integer Sequences 27
(2024), Article 24.8.5, Corollary 12 (`jis-2024-24.8.5-cor-12`). -/
public theorem pairwise_non_coprime_density_eq_tsum_moebius_conv {k : ℕ}
    (_hk : 2 ≤ k) :
    ∑' n : Fin k → ℕ,
        (∑ d ∈ Fintype.piFinset (fun i => Nat.divisors (n i + 1)),
            (∏ i, (ArithmeticFunction.moebius (d i) : ℝ)) *
              (if coprimePairCount (fun i => (n i + 1) / d i) = 0 then 1 else 0)) /
          ∏ i, ((n i : ℝ) + 1) =
      ∑ j ∈ range (k * (k - 1) / 2 + 1), (-1 : ℝ) ^ j *
        ∑ E ∈ (univ.filter fun e : Fin k × Fin k => e.1 < e.2).powersetCard j,
          coprimalityDensity E := by
  let edges := univ.filter fun e : Fin k × Fin k => e.1 < e.2
  have hβ (m : Fin k → ℕ) : (if coprimePairCount m = 0 then (1 : ℝ) else 0) =
      ∑ j ∈ range (k * (k - 1) / 2 + 1), (-1 : ℝ) ^ j *
        ∑ E ∈ edges.powersetCard j, (coprimalityIndicator E m : ℝ) := by
    have h := congrArg (Int.cast : ℤ → ℝ) (exactly_coprime_pairs_inclusion_exclusion 0 m)
    push_cast at h
    simpa [edges, Nat.range_succ_eq_Icc_zero] using h
  have hsum := hasSum_sum (s := range (k * (k - 1) / 2 + 1)) fun j _ =>
    (hasSum_sum (s := edges.powersetCard j) fun E hE =>
      hasSum_moebius_conv_coprimalityIndicator E fun e he =>
        (mem_filter.mp ((mem_powersetCard.mp hE).1 he)).2).mul_left ((-1 : ℝ) ^ j)
  apply HasSum.tsum_eq
  refine hsum.congr_fun fun n => ?_
  simp only [hβ, mul_sum, sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun E _ => sum_congr rfl fun d _ => ?_
  rw [← mul_div_assoc, mul_left_comm]

end MetaMathlibExt
