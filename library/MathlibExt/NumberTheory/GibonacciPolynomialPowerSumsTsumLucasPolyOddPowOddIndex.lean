/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import MathlibExt.NumberTheory.GeneralizedFibonacciPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import MathlibExt.NumberTheory.GibonacciPolynomialPowerSums
import MathlibExt.NumberTheory.LucasPolynomialOddPowerSub
import MathlibExt.NumberTheory.Recurrences.LucasPolynomialSquareFamily

/-!
# Odd-power sums with odd-index Lucas polynomial denominators

For real `x > 0`, positive natural `k` and natural `m`, with `M = (k + 1) / 2` for odd `k`
and `M = k / 2` for even `k`, the Catalan identity and the expansion of the difference of two
`(2 * m + 1)`-st powers of Lucas polynomials express each summand, centered at the odd index
`2 * (n + M) + 1`, as a difference of reciprocal powers for odd `k`, and as `1 / (x ^ 2 + 4)`
times such a difference for even `k`. The differences telescope to the first `k` reciprocal
powers at even indices for odd `k` and at odd indices for even `k`.

## References

* Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
  The Fibonacci Quarterly 62 (2024), no. 2, 147–156, Theorem 1.8,
  using Lemmas 2.1, 2.4, 2.5 and 4.2.
* The summand reduction adapts `tsum_fibPoly_odd_pow_even_index` from
  `MathlibExt.NumberTheory.GibonacciPolynomialOddPowerEvenIndex`, with the Lucas odd-power
  expansion `lucasPoly_pow_odd_sub` from
  `MathlibExt.NumberTheory.LucasPolynomialOddPowerSub` in place of the Fibonacci one.
  Positivity uses `pos_of_gibonacci_recurrence` from
  `MathlibExt.NumberTheory.Recurrences.LucasPolynomialSquareFamily`.
-/

namespace MetaMathlibExt

open Polynomial

/-- The Fibonacci polynomials `f_n(x)`. -/
local notation "𝔣" => generalizedFibonacciPolynomial 0 1 X 1

/-- The Lucas polynomials `ℓ_n(x)`. -/
local notation "𝔩" => generalizedFibonacciPolynomial 2 X X 1

/-- The paper's lower summation limit `M`: `(k + 1)/2` for odd `k`, `k/2` for even `k`. -/
local notation "𝔐[" k "]" => ite (Odd k) ((k + 1) / 2) (k / 2)

-- The positivity hypothesis `hk` is kept, under its wanted name, for fidelity to the source's
-- statement; Lucas values are positive at every index, so the proof does not need it.
set_option linter.unusedVariables false in
/-- **Odd-power sums with odd-index Lucas polynomial denominators.** Let $f_n$ and $\ell_n$
denote the Fibonacci and Lucas polynomials, given by $f_0 = 0$, $f_1 = 1$, $\ell_0 = 2$,
$\ell_1 = x$ and $g_{n+2} = x g_{n+1} + g_n$ for $g \in \{f, \ell\}$, evaluated at a real number
$x > 0$, let $k$ be a positive integer and $m$ a natural number, and put $M = (k + 1)/2$ if $k$ is
odd and $M = k/2$ if $k$ is even. If $k$ is odd, then
$$\sum_{n \ge M} \frac{\sum_{j=0}^{m} \binom{2m+1}{j} \ell_{(2n+1)(2m+1-2j)} \ell_{k(2m+1-2j)}}
{\left(\ell_{2n+1}^2 + (x^2 + 4) f_k^2\right)^{2m+1}}
= \sum_{r=1}^{k} \frac{1}{\ell_{2r}^{2m+1}},$$
and if $k$ is even, then
$$\sum_{n \ge M} \frac{\sum_{j=0}^{m} (-1)^j \binom{2m+1}{j} f_{(2n+1)(2m+1-2j)} f_{k(2m+1-2j)}}
{\left(\ell_{2n+1}^2 - (x^2 + 4) f_k^2\right)^{2m+1}}
= \frac{1}{x^2 + 4} \sum_{r=1}^{k} \frac{1}{\ell_{2r-1}^{2m+1}}.$$

Source: Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
The Fibonacci Quarterly 62 (2024), Article linzhou02172024,
Theorem 1.8 (`fq-2024-linzhou02172024-thm-1.8`). -/
public theorem tsum_lucasPoly_odd_pow_odd_index {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hk : 0 < k) (m : ℕ) :
    (Odd k → ∑' n : ℕ, (∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) *
          aeval x (𝔩 ((2 * (n + 𝔐[k]) + 1) * (2 * m + 1 - 2 * j))) *
            aeval x (𝔩 (k * (2 * m + 1 - 2 * j)))) /
        (aeval x (𝔩 (2 * (n + 𝔐[k]) + 1)) ^ 2 + (x ^ 2 + 4) * aeval x (𝔣 k) ^ 2) ^
          (2 * m + 1) =
      ∑ r ∈ Finset.Icc 1 k, 1 / aeval x (𝔩 (2 * r)) ^ (2 * m + 1)) ∧
    (Even k → ∑' n : ℕ, (∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) * (-1) ^ j *
          aeval x (𝔣 ((2 * (n + 𝔐[k]) + 1) * (2 * m + 1 - 2 * j))) *
            aeval x (𝔣 (k * (2 * m + 1 - 2 * j)))) /
        (aeval x (𝔩 (2 * (n + 𝔐[k]) + 1)) ^ 2 - (x ^ 2 + 4) * aeval x (𝔣 k) ^ 2) ^ (2 * m + 1) =
      1 / (x ^ 2 + 4) * ∑ r ∈ Finset.Icc 1 k, 1 / aeval x (𝔩 (2 * r - 1)) ^ (2 * m + 1)) := by
  let L : ℕ → ℝ := fun i ↦ aeval x (𝔩 i)
  let F : ℕ → ℝ := fun i ↦ aeval x (𝔣 i)
  have hLpos : ∀ n, 0 < L n :=
    pos_of_gibonacci_recurrence hx L (fun n ↦ by simp [L]) (by simp [L, map_ofNat])
      (by simpa [L] using hx)
  -- Factoring the denominator puts both parity cases over the same product.
  have hquot (N : ℕ) (hle : k ≤ N) :
      (L (N + k) ^ (2 * m + 1) - L (N - k) ^ (2 * m + 1)) /
          (L N ^ 2 + (-1) ^ (N + k) * ((x ^ 2 + 4) * F k ^ 2)) ^ (2 * m + 1) =
        1 / L (N - k) ^ (2 * m + 1) - 1 / L (N + k) ^ (2 * m + 1) := by
    have hcat := congrArg (aeval x) (gibonacciPoly_mul_sub_sq hle).2
    simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_add, map_ofNat,
      aeval_X] at hcat
    have hprod : L N ^ 2 + (-1) ^ (N + k) * ((x ^ 2 + 4) * F k ^ 2) =
        L (N - k) * L (N + k) := by
      dsimp only [L, F]
      linear_combination -hcat
    rw [hprod, mul_pow,
      div_sub_div _ _ (pow_ne_zero _ (hLpos _).ne') (pow_ne_zero _ (hLpos _).ne'),
      one_mul, mul_one]
  have hpow : 0 < 2 * m + 1 := by omega
  constructor
  · intro ho
    have hM : 2 * 𝔐[k] = k + 1 := by
      rw [ite_eq_left ho]
      obtain ⟨t, ht⟩ := ho
      omega
    calc
      _ = ∑' n : ℕ, (1 / L (2 * n + 2) ^ (2 * m + 1) -
          1 / L (2 * n + 2 + 2 * k) ^ (2 * m + 1)) := by
        apply tsum_congr
        intro n
        have hle : k ≤ 2 * (n + 𝔐[k]) + 1 := by omega
        have hlo : 2 * (n + 𝔐[k]) + 1 - k = 2 * n + 2 := by omega
        have hhi : 2 * (n + 𝔐[k]) + 1 + k = 2 * n + 2 + 2 * k := by omega
        have hsign : (-1 : ℝ) ^ (2 * (n + 𝔐[k]) + 1 + k) = 1 :=
          Even.neg_one_pow ⟨n + k + 1, by omega⟩
        have hpar : ∀ j : ℕ, (-1 : ℝ) ^ ((2 * (n + 𝔐[k]) + 1 + 1) * j) = 1 := by
          intro j
          rw [pow_mul, Even.neg_one_pow ⟨n + 𝔐[k] + 1, by omega⟩, one_pow]
        have hnum := congrArg (aeval x) ((lucasPoly_pow_odd_sub hle m).1 ho)
        simp only [map_sub, map_pow, map_sum, map_mul, map_natCast, map_neg, map_one,
          hpar, mul_one] at hnum
        have hq := hquot (2 * (n + 𝔐[k]) + 1) hle
        simp only [L, F] at hq
        rw [hnum, hsign, one_mul, hlo, hhi] at hq
        simpa only [L, F] using hq
      _ = _ := by
        rw [tsum_inv_pow_gibonacciPoly_succ_sub_odd hx (Or.inr rfl) ho hpow]
  · intro he
    have hM : 2 * 𝔐[k] = k := by
      rw [ite_eq_right (Nat.not_odd_iff_even.mpr he)]
      obtain ⟨t, ht⟩ := he
      omega
    have hΔ : x ^ 2 + 4 ≠ 0 := by positivity
    calc
      _ = ∑' n : ℕ, 1 / (x ^ 2 + 4) * (1 / L (2 * n + 1) ^ (2 * m + 1) -
          1 / L (2 * n + 1 + 2 * k) ^ (2 * m + 1)) := by
        apply tsum_congr
        intro n
        have hle : k ≤ 2 * (n + 𝔐[k]) + 1 := by omega
        have hlo : 2 * (n + 𝔐[k]) + 1 - k = 2 * n + 1 := by omega
        have hhi : 2 * (n + 𝔐[k]) + 1 + k = 2 * n + 1 + 2 * k := by omega
        have hsign : (-1 : ℝ) ^ (2 * (n + 𝔐[k]) + 1 + k) = -1 :=
          Odd.neg_one_pow ⟨n + k, by omega⟩
        have hoddN : Odd (2 * (n + 𝔐[k]) + 1) := ⟨n + 𝔐[k], rfl⟩
        have hpar : ∀ j : ℕ, (-1 : ℝ) ^ ((2 * (n + 𝔐[k]) + 1) * j) = (-1) ^ j := by
          intro j
          rw [pow_mul, hoddN.neg_one_pow]
        have hnum := congrArg (aeval x) ((lucasPoly_pow_odd_sub hle m).2 he)
        simp only [map_sub, map_pow, map_sum, map_mul, map_natCast, map_neg, map_one,
          map_add, map_ofNat, aeval_X, hpar] at hnum
        have hq := hquot (2 * (n + 𝔐[k]) + 1) hle
        simp only [L, F] at hq
        rw [hnum, hsign, neg_one_mul, ← sub_eq_add_neg, hlo, hhi] at hq
        simp only [L]
        rw [← hq]
        field_simp
      _ = _ := by
        rw [tsum_mul_left, tsum_inv_pow_gibonacciPoly_succ_sub_even hx (Or.inr rfl) he hpow]

end MetaMathlibExt
