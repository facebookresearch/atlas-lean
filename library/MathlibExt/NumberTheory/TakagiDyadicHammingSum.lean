/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TakagiDNodeDyadicValue
import MathlibExt.NumberTheory.Digits.BinaryDigitSum
import Mathlib.Tactic.LinearCombination

/-!
# Cumulative binary digit sums via the Takagi function

For natural numbers `k` and `r` with `r < 2 ^ k`, the cumulative sum of the binary digit sums
of `0, 1, …, 2 ^ k + r - 1` is expressed through the dyadic Takagi value
`takagiNewdef r (k - 1)` and through the divide-and-conquer D-node count `dcDNodes`.

The proof telescopes the D-node difference formula for a single Hamming weight over the
interval `[2 ^ k, 2 ^ k + r)`, starting from the known total over `[0, 2 ^ k)`, and then
rewrites `dcDNodes (2 ^ k + r)` as `2 ^ k * takagiNewdef r (k - 1)`.

## References

* Laura Monroe, *Takagi Function Identities on Dyadic Rationals*,
  Journal of Integer Sequences 27 (2024), Article 24.2.7, Corollary 31.
-/

namespace MetaMathlibExt

open Finset

private theorem dcDNodes_two_pow_eq_zero (k : ℕ) : dcDNodes (2 ^ k) = 0 := by
  have hb (j : ℤ) : takagiBit 0 j = 0 := by simp [takagiBit_eq]
  have ht : takagiNewdef 0 ((k : ℤ) - 1) = 0 := by
    simp [takagiNewdef_eq, takagiEll_succ, hb]
  have h := takagi_dyadic_eq_dcDNodes_div k 0 (Nat.zero_le _)
  rw [ht, add_zero, eq_comm, div_eq_zero_iff] at h
  exact_mod_cast h.resolve_right (pow_ne_zero k two_ne_zero)

private theorem two_mul_sum_add_dcDNodes (k r : ℕ) (hr : r < 2 ^ k) :
    2 * ∑ i ∈ range (2 ^ k + r), (Nat.digits 2 i).sum + dcDNodes (2 ^ k + r) =
      (2 ^ k + r) * k + 2 * r := by
  induction r with
  | zero =>
    rw [add_zero, dcDNodes_two_pow_eq_zero, two_mul_sum_hammingWeight_range_two_pow]
  | succ r ih =>
    have ih := ih (by omega)
    have hlog : Nat.log 2 (2 ^ k + r) = k :=
      Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
    have hw := hammingWeight_eq_dcDNodes_diff (2 ^ k + r) (by positivity)
    rw [hlog] at hw
    rw [← add_assoc, sum_range_succ]
    generalize ∑ i ∈ range (2 ^ k + r), (Nat.digits 2 i).sum = S at ih ⊢
    generalize (Nat.digits 2 (2 ^ k + r)).sum = w at hw ⊢
    generalize dcDNodes (2 ^ k + r) = d at ih hw
    generalize dcDNodes (2 ^ k + r + 1) = d' at hw ⊢
    have ih' : (2 * S + d : ℚ) = (2 ^ k + r) * k + 2 * r := by exact_mod_cast ih
    have hq : (2 * (S + w) + d' : ℚ) = (2 ^ k + (r + 1)) * k + 2 * (r + 1) := by
      linear_combination ih' + 2 * hw
    exact_mod_cast hq

/-- **Cumulative binary digit sums via the Takagi function.** For a natural number $m$, write
$s_1(m)$ for the sum of the binary digits of $m$ and $S_1(m) = \sum_{i=0}^{m-1} s_1(i)$. Let
$k$ and $r$ be natural numbers with $r < 2^k$, and put $n = 2^k + r$ and $x = r / 2^k$. Write
$\tau(x)$ for the Takagi value of the dyadic presentation $r / 2^k$, and $\delta(n)$ for the
number of $D$-nodes of the divide-and-conquer tree on $n$ leaves, given by $\delta(1) = 0$,
$\delta(2m) = 2 \delta(m)$ and $\delta(2m + 1) = \delta(m) + \delta(m + 1) + 1$ for $m \ge 1$.
Then $S_1(n) = (nk + 2^k (2x - \tau(x)))/2$, $S_1(n) = (nk + 2r - 2^k \tau(x))/2$ and
$S_1(n) = (nk + 2r - \delta(n))/2$.

Source: Laura Monroe, *Takagi Function Identities on Dyadic Rationals*, Journal of Integer
Sequences 27 (2024), Article 24.2.7, Corollary 31 (`jis-2024-24.2.7-cor-31`). -/
public theorem sum_hammingWeight_range_eq_takagi_dcDNodes (k r : ℕ) (hr : r < 2 ^ k) :
    ((∑ i ∈ range (2 ^ k + r), (Nat.digits 2 i).sum : ℕ) : ℝ) =
        (((2 ^ k + r : ℕ) : ℝ) * k +
          2 ^ k * (2 * ((r : ℝ) / 2 ^ k) - takagiNewdef r ((k : ℤ) - 1))) / 2 ∧
      ((∑ i ∈ range (2 ^ k + r), (Nat.digits 2 i).sum : ℕ) : ℝ) =
        (((2 ^ k + r : ℕ) : ℝ) * k + 2 * r - 2 ^ k * takagiNewdef r ((k : ℤ) - 1)) / 2 ∧
      ((∑ i ∈ range (2 ^ k + r), (Nat.digits 2 i).sum : ℕ) : ℝ) =
        (((2 ^ k + r : ℕ) : ℝ) * k + 2 * r - dcDNodes (2 ^ k + r)) / 2 := by
  have h := two_mul_sum_add_dcDNodes k r hr
  have hR : (2 * ((∑ i ∈ range (2 ^ k + r), (Nat.digits 2 i).sum : ℕ) : ℝ) +
      dcDNodes (2 ^ k + r) : ℝ) = (2 ^ k + r) * k + 2 * r := by exact_mod_cast h
  have hτ : 2 ^ k * takagiNewdef r ((k : ℤ) - 1) = dcDNodes (2 ^ k + r) := by
    rw [takagi_dyadic_eq_dcDNodes_div k r hr.le]
    field_simp
  have hx : (2 ^ k : ℝ) * (2 * ((r : ℝ) / 2 ^ k)) = 2 * r := by field_simp
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_sub, hx, hτ]; linarith
  · rw [hτ]; linarith
  · linarith
end MetaMathlibExt
