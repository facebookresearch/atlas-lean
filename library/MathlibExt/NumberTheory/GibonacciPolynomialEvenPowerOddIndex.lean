/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.NumberTheory.GeneralizedFibonacciPolynomial
import MathlibExt.NumberTheory.GibonacciPolynomialPowerSums
import MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsFibPolyPowEvenSub

/-!
# Even-power series over odd-indexed Fibonacci polynomials

For real `x > 0` and positive natural numbers `k` and `m`, the Catalan identity and the
expansion of a difference of `2m`-th powers rewrite each summand as a scaled difference of
reciprocal powers. At the first odd center, the lower index is 2 for odd `k` and 1 for even `k`.
In each case the upper index is `2 * k` ahead, so the first `k` reciprocal powers of the
corresponding parity remain after telescoping. The assumption `x > 0` makes explicit the
nonvanishing and convergence needed for the reciprocal sums.

## References

* Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
  The Fibonacci Quarterly 62 (2024), no. 2, 147–156, Theorem 1.3 (pp. 148, 152)
  and Lemmas 2.1, 2.4, 2.5, and 3.1.
* Thomas Koshy, *Sums Involving Gibonacci Polynomial Squares*, The Fibonacci Quarterly
  61 (2023), no. 2, 98–104, §1.1, Eq. (4), and §1.3, Lemmas 3–4 (cited by Lin and Zhou
  for the Catalan and telescoping identities).
* Thomas Koshy, *Additional Sums Involving Gibonacci Polynomials*, The Fibonacci Quarterly
  61 (2023), no. 1, 12–20, §2.1, Lemmas 3–4 (the reciprocal cases of the telescoping identities).
* Thomas Koshy, *Fibonacci and Lucas Numbers with Applications*, vol. 2,
  John Wiley & Sons, 2019, §31.1 (the Binet formula used in Lin and Zhou's Lemma 3.1).
-/

namespace MetaMathlibExt

open Polynomial

local notation "𝔣" => generalizedFibonacciPolynomial 0 1 X 1
local notation "𝔐[" k "]" => ite (Odd k) ((k + 1) / 2) (k / 2)
local notation "𝔱[" k ", " r "]" => ite (Odd k) (2 * r) (2 * r - 1)

/-- **Even-power series over odd-indexed Fibonacci polynomials.** Let $x > 0$ be real, let $f_n$
denote the Fibonacci polynomials evaluated at $x$, given by $f_0 = 0$, $f_1 = 1$ and
$f_{n+2} = x f_{n+1} + f_n$, and let $k$ and $m$ be positive integers. Put $M = (k + 1)/2$ and
$t_r = 2r$ if $k$ is odd, and $M = k/2$ and $t_r = 2r - 1$ if $k$ is even. Then
$$\sum_{n=0}^{\infty} \frac{\sum_{j=0}^{m-1} \binom{2m}{j} (-1)^{kj} f_{2k(m-j)}
f_{(4(n+M)+2)(m-j)}}{\left(f_{2(n+M)+1}^2 + (-1)^k f_k^2\right)^{2m}} =
(x^2 + 4)^{m-1} \sum_{r=1}^{k} \frac{1}{f_{t_r}^{2m}}.$$

This is the source's sum over $n \ge M$ with the summation index shifted to start at $0$.

Source: Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
The Fibonacci Quarterly 62 (2024), Article linzhou02172024,
Theorem 1.3 (`fq-2024-linzhou02172024-thm-1.3`). -/
public theorem tsum_fibPoly_even_pow_odd_index {x : ℝ} (hx : 0 < x) {k m : ℕ}
    (hk : 0 < k) (hm : 0 < m) :
    ∑' n : ℕ, (∑ j ∈ Finset.range m, ((2 * m).choose j : ℝ) * (-1) ^ (k * j) *
          aeval x (𝔣 (2 * k * (m - j))) * aeval x (𝔣 ((4 * (n + 𝔐[k]) + 2) * (m - j)))) /
        (aeval x (𝔣 (2 * (n + 𝔐[k]) + 1)) ^ 2 + (-1) ^ k * aeval x (𝔣 k) ^ 2) ^ (2 * m) =
      (x ^ 2 + 4) ^ (m - 1) * ∑ r ∈ Finset.Icc 1 k, 1 / aeval x (𝔣 𝔱[k, r]) ^ (2 * m) := by
  let F (i : ℕ) : ℝ := aeval x (𝔣 i)
  have hpos (i : ℕ) : 0 < F (i + 1) := by
    induction i using Nat.twoStepInduction with
    | zero => simp [F]
    | one => simpa [F] using hx
    | more i hi hi' =>
      change 0 < F ((i + 1) + 2)
      have hrec : F ((i + 1) + 2) = x * F (i + 2) + F (i + 1) := by simp [F]
      rw [hrec]
      exact add_pos (mul_pos hx hi') hi
  let d : ℕ := if Odd k then 2 else 1
  have hd : 0 < d := by by_cases ho : Odd k <;> simp [d, ho]
  have hstart : 2 * 𝔐[k] + 1 = k + d := by
    by_cases ho : Odd k
    · simp only [d, ite_eq_left ho]
      obtain ⟨j, hj⟩ := ho
      omega
    · simp only [d, ite_eq_right ho]
      obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp ho
      omega
  calc
    _ = ∑' n : ℕ, (x ^ 2 + 4) ^ (m - 1) *
        (1 / F (2 * n + d) ^ (2 * m) - 1 / F (2 * n + d + 2 * k) ^ (2 * m)) := by
      refine tsum_congr fun n ↦ ?_
      let N := 2 * (n + 𝔐[k]) + 1
      have hN : N = 2 * n + k + d := by dsimp [N]; omega
      have hle : k ≤ N := by omega
      have hlo : N - k = 2 * n + d := by omega
      have hhi : N + k = 2 * n + d + 2 * k := by omega
      have hsign : (-1 : ℝ) ^ (N + k + 1) = (-1) ^ k := by
        rw [show N + k + 1 = 2 * (n + 𝔐[k] + 1) + k by dsimp [N]; omega,
          pow_add, (even_two_mul _).neg_one_pow, one_mul]
      have hnum := congrArg (aeval x) (fibPoly_pow_even_sub hle m)
      simp only [map_mul, map_pow, map_sub, map_add, map_sum, map_natCast,
        map_ofNat, map_neg, map_one, aeval_X] at hnum
      simp_rw [pow_mul (-1 : ℝ) (N + k + 1), hsign, ← pow_mul (-1 : ℝ) k] at hnum
      have hcat := congrArg (aeval x) (gibonacciPoly_mul_sub_sq hle).1
      simp only [map_sub, map_mul, map_pow, map_neg, map_one, hsign] at hcat
      have hden : F N ^ 2 + (-1) ^ k * F k ^ 2 = F (N - k) * F (N + k) := by
        rw [mul_comm (F (N - k)), add_comm]
        exact (sub_eq_iff_eq_add.mp hcat).symm
      have hpow_ne (i : ℕ) (hi : 0 < i) : F i ^ (2 * m) ≠ 0 := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
        exact pow_ne_zero _ (hpos j).ne'
      have hlo_ne := hpow_ne (2 * n + d) (by omega)
      have hhi_ne := hpow_ne (2 * n + d + 2 * k)
        (lt_of_lt_of_le (Nat.mul_pos (by decide) hk) (Nat.le_add_left _ _))
      change (∑ j ∈ Finset.range m, ((2 * m).choose j : ℝ) * (-1) ^ (k * j) *
        F (2 * k * (m - j)) * F ((4 * (n + 𝔐[k]) + 2) * (m - j))) /
        (F N ^ 2 + (-1) ^ k * F k ^ 2) ^ (2 * m) = _
      rw [show 4 * (n + 𝔐[k]) + 2 = 2 * N by dsimp [N]; omega, ← hnum, hden,
        mul_pow, hlo, hhi, mul_div_assoc, div_sub_div _ _ hlo_ne hhi_ne, one_mul, mul_one]
    _ = _ := by
      rw [tsum_mul_left]
      refine congrArg ((x ^ 2 + 4) ^ (m - 1) * ·) ?_
      have hm' : 0 < 2 * m := Nat.mul_pos (by decide) hm
      by_cases ho : Odd k
      · simpa only [d, ite_eq_left ho, F] using
          tsum_inv_pow_gibonacciPoly_succ_sub_odd (g := 𝔣) hx (Or.inl rfl) ho hm'
      · simpa only [d, ite_eq_right ho, F] using
          tsum_inv_pow_gibonacciPoly_succ_sub_even (g := 𝔣) hx (Or.inl rfl)
            (Nat.not_odd_iff_even.mp ho) hm'

end MetaMathlibExt
