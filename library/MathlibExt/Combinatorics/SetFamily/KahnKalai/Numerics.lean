/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Numerical estimates for the Park–Pham iteration

The per-round error terms of the iteration in B. Park and J. Vondrák, *A simple proof of the
non-uniform Kahn–Kalai conjecture* (arXiv:2306.12576v1), §2.3, p. 6, with `L = 6`, and the
elementary inequalities that turn their bound into `p ≤ 6 q log₂(2ℓ)`.
-/

@[expose] public section

namespace KahnKalai

open Finset

/-- **Error term of one round.** For naturals $L$ and $i$,
$s_L(i) = \sum_{j = 2^i}^{2^{i+1} - 1} \binom{2^{i+1} - 1}{j} / L^j$, with Lean's convention
$x / 0 = 0$ (so $s_0(i) = 0$; it is used for $L \ge 1$). -/
noncomputable def roundError (L i : ℕ) : ℝ :=
  ∑ j ∈ Icc (2 ^ i) (2 ^ (i + 1) - 1), ((2 ^ (i + 1) - 1).choose j : ℝ) / (L : ℝ) ^ j

/-- **Total error of k rounds.** $\sigma_L(k) = \sum_{i < k} s_L(i)$, where
$s_L(i) = \sum_{j = 2^i}^{2^{i+1} - 1} \binom{2^{i+1} - 1}{j} / L^j$ (with $x / 0 = 0$). -/
noncomputable def errorSum (L k : ℕ) : ℝ :=
  ∑ i ∈ range k, roundError L i

-- Each round's error term is nonnegative.
theorem roundError_nonneg (L i : ℕ) : 0 ≤ roundError L i :=
  sum_nonneg fun _ _ => by positivity

/-- For `L = 6`, $s_6(i) \le \frac35 (2/3)^{2^i}$: bound each binomial coefficient by
$2^{2^{i+1} - 1}$ and sum the geometric tail. -/
private lemma roundError_six_le (i : ℕ) : roundError 6 i ≤ 3 / 5 * (2 / 3 : ℝ) ^ (2 ^ i) := by
  have hN : 2 ^ (i + 1) - 1 + 1 = 2 * 2 ^ i := by
    have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have h4 : (2 : ℝ) ^ (2 ^ (i + 1) - 1) * 2 = 4 ^ (2 ^ i) := by
    rw [← pow_succ, hN, pow_mul]; norm_num
  unfold roundError
  calc ∑ j ∈ Icc (2 ^ i) (2 ^ (i + 1) - 1), ((2 ^ (i + 1) - 1).choose j : ℝ) / (6 : ℕ) ^ j
      ≤ ∑ j ∈ Ico (2 ^ i) (2 ^ (i + 1) - 1 + 1),
          (2 : ℝ) ^ (2 ^ (i + 1) - 1) * (1 / 6 : ℝ) ^ j := by
        rw [Finset.Ico_add_one_right_eq_Icc]
        refine sum_le_sum fun j _ => ?_
        rw [one_div_pow, mul_one_div]
        push_cast
        gcongr
        exact_mod_cast Nat.choose_le_two_pow _ _
    _ = (2 : ℝ) ^ (2 ^ (i + 1) - 1) * ∑ j ∈ Ico (2 ^ i) (2 ^ (i + 1) - 1 + 1), (1 / 6 : ℝ) ^ j := by
        rw [mul_sum]
    _ ≤ (2 : ℝ) ^ (2 ^ (i + 1) - 1) * ((1 / 6 : ℝ) ^ (2 ^ i) / (1 - 1 / 6)) := by
        gcongr
        exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = 3 / 5 * (2 / 3 : ℝ) ^ (2 ^ i) := by
        simp only [show (2 / 3 : ℝ) = 4 / 6 by norm_num, div_pow, one_pow]
        rw [← h4]
        field_simp
        ring

private lemma roundError_six_zero : roundError 6 0 = 1 / 6 := by
  norm_num [roundError]

private lemma roundError_six_one : roundError 6 1 = 19 / 216 := by
  rw [roundError, show Icc (2 ^ 1) (2 ^ (1 + 1) - 1) = {2, 3} by decide]
  norm_num [Nat.choose]

/-- The induction invariant: $\sigma_6(k + 2) + (2/3)^{2^{k+2}} \le 1/2$. -/
private lemma errorSum_six_add_le (k : ℕ) :
    errorSum 6 (k + 2) + (2 / 3 : ℝ) ^ (2 ^ (k + 2)) ≤ 1 / 2 := by
  induction k with
  | zero =>
    rw [errorSum, sum_range_succ, sum_range_succ, sum_range_zero, roundError_six_zero,
      roundError_six_one]
    norm_num
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, errorSum, sum_range_succ, ← errorSum]
    have hx : (2 / 3 : ℝ) ^ (2 ^ (k + 2 + 1)) = ((2 / 3 : ℝ) ^ (2 ^ (k + 2))) ^ 2 := by
      rw [← pow_mul, ← pow_succ]
    have hx0 : 0 ≤ (2 / 3 : ℝ) ^ (2 ^ (k + 2)) := by positivity
    have hx1 : (2 / 3 : ℝ) ^ (2 ^ (k + 2)) ≤ 16 / 81 := by
      have h4 : 4 ≤ 2 ^ (k + 2) := by
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        rw [pow_add]; omega
      calc (2 / 3 : ℝ) ^ (2 ^ (k + 2)) ≤ (2 / 3 : ℝ) ^ 4 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) h4
        _ = 16 / 81 := by norm_num
    have hs := roundError_six_le (k + 2)
    rw [hx]
    nlinarith

/-- **The total error for L = 6 is at most 1/2.** For every natural number $k$,
$\sigma_6(k) \le 1/2$, where
$\sigma_L(k) = \sum_{i < k} \sum_{j = 2^i}^{2^{i+1} - 1} \binom{2^{i+1} - 1}{j} / L^j$. -/
theorem errorSum_six_le_half (k : ℕ) : errorSum 6 k ≤ 1 / 2 := by
  have h := errorSum_six_add_le k
  have hx : 0 ≤ (2 / 3 : ℝ) ^ (2 ^ (k + 2)) := by positivity
  have hmono : errorSum 6 k ≤ errorSum 6 (k + 2) :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
      fun i _ _ => roundError_nonneg 6 i
  linarith

/-- **Bernoulli's inequality, in the form used for the sampling probability.**
For real $q \le 2$ and every natural number $n$, $1 - (1 - q)^n \le n q$. -/
theorem one_sub_one_sub_pow_le {q : ℝ} (hq2 : q ≤ 2) (n : ℕ) :
    1 - (1 - q) ^ n ≤ n * q := by
  have h := one_add_mul_le_pow (a := -q) (by linarith) n
  simp only [mul_neg, ← sub_eq_add_neg] at h
  linarith

-- For $q \in [0, 1]$ and a natural $L$, $L q (1 - q)^L \le 1 - (1 - q)^L$.
theorem mul_mul_one_sub_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (L : ℕ) :
    L * q * (1 - q) ^ L ≤ 1 - (1 - q) ^ L := by
  have h1 := one_add_mul_le_pow (a := q) (by linarith) L
  have h2 : (1 - q) ^ L * (1 + q) ^ L ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h3 : 0 ≤ (1 - q) ^ L := pow_nonneg (by linarith) _
  nlinarith [mul_le_mul_of_nonneg_left h1 h3]

-- Every natural number $r$ satisfies $r \le 2^{\lfloor \log_2 r \rfloor + 1} - 1$.
theorem le_two_pow_log_succ_sub_one (r : ℕ) :
    r ≤ 2 ^ (Nat.log 2 r + 1) - 1 := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) r
  rw [Nat.succ_eq_add_one] at h
  omega

-- For `1 ≤ r`, $\lfloor \log_2 r \rfloor + 1 \le \log_2 (2 r)$.
theorem log_succ_le_logb {r : ℕ} (hr : 1 ≤ r) :
    ((Nat.log 2 r + 1 : ℕ) : ℝ) ≤ Real.logb 2 (2 * r) := by
  have h := Real.natLog_le_logb r 2
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  rw [Real.logb_mul (by norm_num) hr0, Real.logb_self_eq_one (by norm_num)]
  push_cast at h ⊢
  linarith

end KahnKalai
