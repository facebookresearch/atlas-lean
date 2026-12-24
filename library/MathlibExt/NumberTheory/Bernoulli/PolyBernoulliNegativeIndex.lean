/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.Bernoulli.PolyBernoulliDuality

/-!
# Poly-Bernoulli numbers of negative index as sums of Stirling numbers

For natural numbers `n` and `k`, the poly-Bernoulli number `polyBernoulli n (-k)`, defined in
`MathlibExt.NumberTheory.Bernoulli.PolyBernoulliDuality` as an alternating sum of Stirling numbers,
equals `∑ j ∈ range (min n k + 1), (j !) ^ 2 * S(n + 1, j + 1) * S(k + 1, j + 1)`, where `S` is
`Nat.stirlingSecond`.

## Main results

* `polyBernoulli_neg_eq_sum_stirlingSecond`: the closed formula above.

## References

* M. Y. Yim, L. A. Sadun, I. R. Fiete and T. Taillefumier, *Place-cell capacity and volatility
  with grid-like inputs*, eLife 10 (2021), e62702, Appendix 2, Eq. (47).
-/

public section

namespace MetaMathlibExt

open Finset

/-- **Poly-Bernoulli numbers of negative index as sums of Stirling numbers.** For natural numbers
$n$ and $k$, let $B_n^{(-k)}$ be the poly-Bernoulli number of index $n$ and order $-k$, given by
$B_n^{(-k)} = (-1)^n \sum_{r=0}^{n} (-1)^r \, r! \, S(n, r) \, (r+1)^k$, where $S(n, r)$ is the
Stirling number of the second kind, the number of partitions of an $n$-element set into $r$
non-empty blocks (with $S(0, 0) = 1$). Then

$$B_n^{(-k)} = \sum_{j=0}^{\min(n,k)} (j!)^2 \, S(n+1, j+1) \, S(k+1, j+1).$$

Source: derived here, as a corollary of `F_eq_T` and `G_eq_T`, for the second equality of Eq. (47)
of M. Y. Yim, L. A. Sadun, I. R. Fiete and T. Taillefumier, *Place-cell capacity and volatility with
grid-like inputs*, eLife 10 (2021), e62702, Appendix 2, Proposition 8, Eq. (47), which states it
there with $n = \lambda_2$ and $k = \lambda_1$ the integer periods of two grid modules, and with the
poly-Bernoulli numbers introduced through a generating function (Eq. (61)). -/
theorem polyBernoulli_neg_eq_sum_stirlingSecond (n k : ℕ) :
    polyBernoulli n (-(k : ℤ)) =
      ∑ j ∈ range (min n k + 1), (j.factorial : ℚ) ^ 2 *
        (Nat.stirlingSecond (n + 1) (j + 1) : ℚ) * (Nat.stirlingSecond (k + 1) (j + 1) : ℚ) := by
  rw [polyBernoulli_neg_rw n k polyBernoulli (fun _ _ => rfl), F_eq_T, ← G_eq_T, Gsum]
  -- the terms with `j > n` vanish because `S(n + 1, j + 1) = 0`
  symm
  refine sum_subset (range_mono (by omega)) fun j hj hjn => ?_
  simp only [mem_range] at hj hjn
  simp [Nat.stirlingSecond_eq_zero_of_lt (show n + 1 < j + 1 by omega)]

end MetaMathlibExt
