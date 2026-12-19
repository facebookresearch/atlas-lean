/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Ramanujan.Part1Ch5Entry10bEuleriansymmetry

/-!
# The Alzer–Richards identity for Euler numbers

The identity is proved with formal power series over `ℚ`. The central power sums `T(k, i)` are
`i!` times the coefficient of `X ^ i` in the `k`-th power of the series of `cosh`, and the Euler
numbers are `i!` times the coefficients of its inverse, which is the generating-function fact
`euler_cosh` of `Part1Ch5Entry10bEuleriansymmetry`. Both sides of the identity are then `n!` times
the coefficient of `X ^ n` in `sech * (1 + cosh) ^ (n + 1) - sech` and in
`((1 + cosh) ^ (n + 1) - 1) / cosh` respectively, and these two series agree.

## References

* [Horst Alzer and Kendall C. Richards, *Extensions of Some Combinatorial Identities and Various
  Related Results*, INTEGERS 25 (2025), Article A61](https://math.colgate.edu/~integers/z61/z61.pdf),
  Theorem 6.
-/

namespace MetaMathlibExt

open Finset PowerSeries
open MathlibExt.Analysis.Ramanujan.Part1Ch5.Entry10bEuleriansymmetry
  (chapter5EulerEven eulerEGF coshPS coeff_eulerEGF coeff_coshPS euler_cosh)

namespace sum_eulerNumber_mul_sum_centralPowerSum

private lemma coeff_rescale_exp (a : ℚ) (i : ℕ) :
    coeff i (rescale a (exp ℚ)) = a ^ i / i.factorial := by
  simp [coeff_rescale, coeff_exp, div_eq_mul_inv, mul_comm]

private lemma rescale_exp_pow (a : ℚ) (j : ℕ) :
    rescale a (exp ℚ) ^ j = rescale ((j : ℚ) * a) (exp ℚ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, exp_mul_exp_eq_exp_add]
    congr 2
    push_cast
    ring

private lemma coshPS_pow (k : ℕ) : coshPS ^ k = (∑ j ∈ range (k + 1),
      rescale (((k : ℚ) - 2 * j)) (exp ℚ) * C (k.choose j : ℚ)) * C (((2 : ℚ) ^ k)⁻¹) := by
  unfold coshPS
  rw [mul_pow, add_comm, add_pow, ← map_pow, Finset.sum_mul, Finset.sum_mul]
  apply sum_congr rfl
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [rescale_exp_pow, exp_pow_eq_rescale_exp, exp_mul_exp_eq_exp_add]
  have h : (j : ℚ) * -1 + ((k - j : ℕ) : ℚ) = (k : ℚ) - 2 * j := by
    rw [Nat.cast_sub hjk]; ring
  rw [h, inv_pow, map_natCast]

private lemma coeff_cosh_pow (k i : ℕ) :
    (i.factorial : ℚ) * coeff i (coshPS ^ k) =
      (∑ j ∈ range (k + 1), (k.choose j : ℚ) * ((k : ℚ) - 2 * j) ^ i) / 2 ^ k := by
  have hf : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  rw [coshPS_pow, coeff_mul_C, map_sum]
  simp only [coeff_mul_C, coeff_rescale_exp]
  have : ∑ j ∈ range (k + 1), ((k : ℚ) - 2 * j) ^ i / (i.factorial : ℚ) * (k.choose j : ℚ) =
      (∑ j ∈ range (k + 1), (k.choose j : ℚ) * ((k : ℚ) - 2 * j) ^ i) / i.factorial := by
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro j _
    ring
  rw [this]
  field_simp

/-- `1 + cosh` raised to `m`, expanded in powers of `cosh`. -/
private lemma one_add_cosh_pow (m : ℕ) :
    (1 + coshPS) ^ m = ∑ ν ∈ range (m + 1), coshPS ^ ν * C (m.choose ν : ℚ) := by
  rw [add_comm, add_pow]
  apply sum_congr rfl
  intro ν _
  rw [one_pow, mul_one, map_natCast]

private lemma coeff_one_add_cosh_pow (n i : ℕ) (T : ℕ → ℕ → ℚ)
    (hT : ∀ k n, T k n = (∑ j ∈ range (k + 1), (k.choose j : ℚ) * ((k : ℚ) - 2 * j) ^ n) / 2 ^ k) :
    (i.factorial : ℚ) * coeff i ((1 + coshPS) ^ (n + 1)) =
      ∑ ν ∈ range (n + 2), ((n + 1).choose ν : ℚ) * T ν i := by
  rw [one_add_cosh_pow, map_sum, mul_sum]
  apply sum_congr rfl
  intro ν _
  rw [coeff_mul_C, hT, ← coeff_cosh_pow]
  ring

private lemma coeff_zero_one_add_cosh_pow (m : ℕ) :
    coeff 0 ((1 + coshPS) ^ m) = 2 ^ m := by
  have h0 : constantCoeff coshPS = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_coshPS]
    norm_num
  rw [coeff_zero_eq_constantCoeff_apply, map_pow, map_add, map_one, h0]
  norm_num

private lemma euler_mul_factorial (k : ℕ) :
    coeff k eulerEGF * k.factorial =
      ((if k % 2 = 1 then 0 else chapter5EulerEven (k / 2) : ℤ) : ℚ) := by
  have hf : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [coeff_eulerEGF]
  split_ifs <;> simp [hf]

/-- The power series `∑_k C(n+1, k+1) cosh^k`; times `cosh` it is `(1 + cosh)^(n+1) - 1`. -/
private lemma cosh_mul_sum (n : ℕ) :
    coshPS * ∑ k ∈ range (n + 1), coshPS ^ k * C ((n + 1).choose (k + 1) : ℚ) =
      (1 + coshPS) ^ (n + 1) - 1 := by
  rw [one_add_cosh_pow, Finset.sum_range_succ' _ (n + 1), mul_sum]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, map_one, one_mul, add_sub_cancel_right]
  apply sum_congr rfl
  intro k _
  ring

private lemma sum_eq_euler_mul (n : ℕ) :
    ∑ k ∈ range (n + 1), coshPS ^ k * C ((n + 1).choose (k + 1) : ℚ) =
      eulerEGF * ((1 + coshPS) ^ (n + 1) - 1) := by
  rw [← cosh_mul_sum, ← mul_assoc, euler_cosh, one_mul]

private lemma rhs_eq (n : ℕ) (T : ℕ → ℕ → ℚ)
    (hT : ∀ k n, T k n = (∑ j ∈ range (k + 1), (k.choose j : ℚ) * ((k : ℚ) - 2 * j) ^ n) / 2 ^ k) :
    ∑ k ∈ range (n + 1), ((n + 1).choose (k + 1) : ℚ) * T k n =
      (n.factorial : ℚ) * coeff n
        (∑ k ∈ range (n + 1), coshPS ^ k * C ((n + 1).choose (k + 1) : ℚ)) := by
  rw [map_sum, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [coeff_mul_C, hT, ← coeff_cosh_pow]
  ring

private lemma lhs_eq (n : ℕ) (T : ℕ → ℕ → ℚ)
    (hT : ∀ k n, T k n = (∑ j ∈ range (k + 1), (k.choose j : ℚ) * ((k : ℚ) - 2 * j) ^ n) / 2 ^ k) :
    (n.factorial : ℚ) * coeff n (eulerEGF * ((1 + coshPS) ^ (n + 1) - 1)) =
      ∑ k ∈ range (n + 1), (n.choose k : ℚ) *
        ((if k % 2 = 1 then 0 else chapter5EulerEven (k / 2) : ℤ) : ℚ) *
        ∑ ν ∈ range (n + 2), ((n + 1).choose ν : ℚ) * T ν (n - k) -
      ((if n % 2 = 1 then 0 else chapter5EulerEven (n / 2) : ℤ) : ℚ) := by
  rw [mul_sub, mul_one, map_sub, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    mul_sub, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [← coeff_one_add_cosh_pow n (n - k) T hT, ← euler_mul_factorial k]
    have hc := Nat.choose_mul_factorial_mul_factorial hkn
    have hc' : (n.choose k : ℚ) * k.factorial * (n - k).factorial = n.factorial := by
      exact_mod_cast hc
    rw [← hc']
    ring
  · rw [mul_comm, euler_mul_factorial]

end sum_eulerNumber_mul_sum_centralPowerSum

-- Keep the source's lower bound on n. The coefficient proof also works at n = 0.
set_option linter.unusedVariables false in
open sum_eulerNumber_mul_sum_centralPowerSum in
/-- **Alzer–Richards identity for Euler numbers.** Let $n \ge 1$ be an integer. For integers
$k, i \ge 0$ let $T(k, i) = 2^{-k} \sum_{j=0}^{k} \binom{k}{j} (k-2j)^i$ (with $0^0 = 1$), and
let $E_k$ be the Euler numbers: $E_k = 0$ for odd $k$, and for even $k$ they are given by
$E_0 = 1$ and $E_{2m} = -\sum_{s=0}^{m-1} \binom{2m}{2s} E_{2s}$ for $m \ge 1$. Then
$$
\sum_{k=0}^{n-1} \binom{n}{k} E_k \sum_{\nu=0}^{n+1} \binom{n+1}{\nu} T(\nu, n-k) +
(2^{n+1} - 1) E_n = \sum_{k=0}^{n} \binom{n+1}{k+1} T(k, n).
$$

With these conventions $1/\cosh x = \sum_{k \ge 0} E_k x^k / k!$.

Source: Horst Alzer and Kendall C. Richards, *Extensions of Some Combinatorial Identities and
Various Related Results*, INTEGERS 25 (2025), Article A61, Theorem 6. -/
public theorem sum_eulerNumber_mul_sum_centralPowerSum {n : ℕ} (hn : 1 ≤ n)
    (T : ℕ → ℕ → ℚ)
    (hT : ∀ k n, T k n = (∑ j ∈ range (k + 1), (k.choose j : ℚ) * ((k : ℚ) - 2 * j) ^ n) / 2 ^ k) :
    ∑ k ∈ range n, (n.choose k : ℚ) *
        ((if k % 2 = 1 then 0 else chapter5EulerEven (k / 2) : ℤ) : ℚ) *
        ∑ ν ∈ range (n + 2), ((n + 1).choose ν : ℚ) * T ν (n - k) +
      (2 ^ (n + 1) - 1) * ((if n % 2 = 1 then 0 else chapter5EulerEven (n / 2) : ℤ) : ℚ) =
    ∑ k ∈ range (n + 1), ((n + 1).choose (k + 1) : ℚ) * T k n := by
  have h0 := coeff_one_add_cosh_pow n 0 T hT
  rw [Nat.factorial_zero, Nat.cast_one, one_mul,
    coeff_zero_one_add_cosh_pow]  at h0
  rw [rhs_eq n T hT,
    sum_eq_euler_mul,
    lhs_eq n T hT, Finset.sum_range_succ,
    Nat.sub_self, ← h0]
  simp only [Nat.choose_self, Nat.cast_one]
  ring

end MetaMathlibExt
