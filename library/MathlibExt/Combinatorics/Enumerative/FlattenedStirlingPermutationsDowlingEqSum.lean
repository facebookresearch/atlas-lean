/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import MathlibExt.Combinatorics.Enumerative.QRWhitneyNumbers
public import MathlibExt.NumberTheory.QRDowlingPolynomial
import Mathlib.Algebra.BigOperators.Intervals
import MathlibExt.Combinatorics.Enumerative.QRDowlingQStirlingExpansion

/-!
# A binomial–Stirling formula for the Dowling numbers

Let $W_{2,1,1}(n, k)$ be the $(q, r)$-Whitney numbers of the second kind with $m = 2$, $r = 1$
and $q = 1$, and let $D_n = \sum_{k=0}^{n} W_{2,1,1}(n, k)$ be the associated Dowling numbers.
This module proves

$$
D_n = \sum_{i=0}^{n} \binom{n}{i} \sum_{k=0}^{n-i} 2^{n-i-k} S(n-i, k)
$$

for every natural number $n$, where $S(a, k)$ are the Stirling numbers of the second kind.

## Main results

* `MetaMathlibExt.qrDowlingNumber_whitneySecond_two_one_one_eq_sum`: the formula for every $n$.
* `MetaMathlibExt.dowling_eq_sum`: the formula for $n \ge 1$.

## Implementation notes

At $q = 1$ the Stirling numbers of the second kind satisfy the recurrence of the $q$-Stirling
numbers of the second kind, so the expansion of the $(q, r)$-Dowling polynomial in $q$-Stirling
numbers (`MetaMathlibExt.eval_qrDowlingPolynomial_whitneySecond`), evaluated at $x = 1$, gives
$D_n = \sum_{j=0}^{n} \binom{n}{j} \sum_{k=0}^{j} 2^{j-k} S(j, k)$. Reflecting the outer sum,
$j = n - i$, gives the formula above.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

/-- **The Dowling numbers as binomial sums of Stirling numbers of the second kind.** Let
$W_{2,1,1}(n, k)$ be the $(q, r)$-Whitney numbers of the second kind with $m = 2$, $r = 1$ and
$q = 1$, that is, the complex numbers given by $W_{2,1,1}(0, 0) = 1$, $W_{2,1,1}(0, k + 1) = 0$,
$W_{2,1,1}(n + 1, 0) = W_{2,1,1}(n, 0)$ and
$W_{2,1,1}(n + 1, k + 1) = W_{2,1,1}(n, k) + (2k + 3) \, W_{2,1,1}(n, k + 1)$ for all natural
numbers $n$ and $k$, and let $D_n = \sum_{k=0}^{n} W_{2,1,1}(n, k)$ be the associated Dowling
numbers. For every natural number $n$, $n = 0$ included,

$$
D_n = \sum_{i=0}^{n} \binom{n}{i} \sum_{k=0}^{n-i} 2^{n-i-k} S(n-i, k),
$$

where $S(a, k)$ are the Stirling numbers of the second kind, with $S(0, 0) = 1$.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling Permutations*,
INTEGERS 24 (2024), Article A104, Corollary 3 (not read; unverified), for $n \ge 1$. The case
$n = 0$ is derived here. -/
public theorem qrDowlingNumber_whitneySecond_two_one_one_eq_sum (n : ℕ) :
    qrDowlingNumber (QRWhitney.whitneySecond 2 1 1) n =
      ((∑ i ∈ range (n + 1), n.choose i *
        ∑ k ∈ range (n - i + 1), 2 ^ (n - i - k) * Nat.stirlingSecond (n - i) k : ℕ) : ℂ) := by
  have hq : ∀ k : ℕ, QRWhitney.qBrack 1 (k + 1) = (k : ℂ) + 1 := fun k => by
    simp [QRWhitney.qBrack]
  have key := eval_qrDowlingPolynomial_whitneySecond 2 1 1 1 n
    (fun a k => (Nat.stirlingSecond a k : ℂ)) (by simp [Nat.stirlingSecond_zero])
    (fun k => by simp [Nat.stirlingSecond_zero_succ])
    (fun a => by simp [Nat.stirlingSecond_succ_zero])
    (fun a k => by
      rw [hq, Nat.stirlingSecond_succ_succ]
      push_cast
      ring)
  have hreflect : (∑ i ∈ range (n + 1), n.choose i *
        ∑ k ∈ range (n - i + 1), 2 ^ (n - i - k) * Nat.stirlingSecond (n - i) k) =
      ∑ j ∈ range (n + 1), n.choose j *
        ∑ k ∈ range (j + 1), 2 ^ (j - k) * Nat.stirlingSecond j k := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hjn, Nat.choose_symm hjn]
  rw [qrDowlingNumber, key, hreflect]
  push_cast
  simp only [one_pow, mul_one]

-- `hn` is kept from the wanted statement; `qrDowlingNumber_whitneySecond_two_one_one_eq_sum`
-- does not need it.
set_option linter.unusedVariables false in
/-- **A binomial–Stirling formula for the Dowling numbers.** Let $W_{2,1,1}(n, k)$ be the
$(q, r)$-Whitney numbers of the second kind with $m = 2$, $r = 1$ and $q = 1$, and let
$D_n = \sum_{k=0}^{n} W_{2,1,1}(n, k)$ be the associated Dowling numbers. For every $n \ge 1$,
$$
D_n = \sum_{i=0}^{n} \binom{n}{i} \sum_{k=0}^{n-i} 2^{n-i-k} S(n-i, k),
$$
where $S(a, k)$ are the Stirling numbers of the second kind, with $S(0, 0) = 1$.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Corollary 3, formula. -/
@[nolint unusedArguments]
public theorem dowling_eq_sum (n : ℕ) (hn : 1 ≤ n) :
    qrDowlingNumber (QRWhitney.whitneySecond 2 1 1) n =
      ((∑ i ∈ Finset.range (n + 1), n.choose i *
        ∑ k ∈ Finset.range (n - i + 1), 2 ^ (n - i - k) * Nat.stirlingSecond (n - i) k : ℕ) : ℂ) :=
  qrDowlingNumber_whitneySecond_two_one_one_eq_sum n

end

end MetaMathlibExt
