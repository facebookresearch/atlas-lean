/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Rates
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Initial and boundary weights for the degree process
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Rates

noncomputable section

open Finset

/-- Limiting mean occurrences of a given sign per variable at density 3.52. -/
def mu : ℝ := 132 / 25

/-- Limiting number of occurrences per variable at density 3.52. -/
def q : ℝ := 264 / 25

-- The total rate is twice the rate for one sign.
theorem q_eq : q = 2 * mu := by norm_num [q, mu]

-- The single-sign mean is positive.
theorem mu_pos : 0 < mu := by norm_num [mu]

-- The total rate is positive.
theorem q_pos : 0 < q := by norm_num [q]

private theorem exp_mu_le : Real.exp mu ≤ 196369876 / 1000000 := by
  apply le_of_pow_le_pow_left₀ (n := 25) (by norm_num) (by norm_num)
  rw [← Real.exp_nat_mul, show (25 : ℕ) * mu = (132 : ℕ) * (1 : ℝ) by norm_num [mu],
    Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 132).trans (by norm_num)

-- A rational upper bound on the exponential of the total rate.
theorem exp_q_le : Real.exp q ≤ 38562 := by
  rw [q_eq, two_mul, Real.exp_add]
  exact (mul_self_le_mul_self (Real.exp_pos mu).le exp_mu_le).trans (by norm_num)

/-- Poisson mass of one signed degree at the initial mean. -/
def freq (i : ℕ) : ℝ := mu ^ i / i.factorial / Real.exp mu

-- Initial Poisson masses are nonnegative.
theorem freq_nonneg (i : ℕ) : 0 ≤ freq i := by
  unfold freq
  have := mu_pos
  positivity

private theorem sum_freq_eq (n : ℕ) : ∑ i ∈ range n, freq i =
    (∑ i ∈ range n, mu ^ i / i.factorial) / Real.exp mu := by
  simp only [freq, div_eq_mul_inv, sum_mul]

private theorem sum_freq_le (n : ℕ) : ∑ i ∈ range n, freq i ≤ 1 := by
  rw [sum_freq_eq, div_le_iff₀ (Real.exp_pos _), one_mul]
  exact Real.sum_le_exp_of_nonneg mu_pos.le _

private theorem atLeast (n : ℕ) (c : ℝ) (hc : c ≤ 1)
    (h : (1 - c) * (196369876 / 1000000) ≤ ∑ i ∈ range n, mu ^ i / i.factorial) :
    1 - c ≤ ∑ i ∈ range n, freq i := by
  rw [sum_freq_eq, le_div_iff₀ (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left exp_mu_le (sub_nonneg.mpr hc)).trans h

private theorem mass15 : 1 - (39664 / 10^8 : ℝ) ≤ ∑ i ∈ range 15, freq i := by
  apply atLeast _ _ (by norm_num)
  norm_num [mu, sum_range_succ, Nat.factorial]

private theorem mass16 : 1 - (12753 / 10^8 : ℝ) ≤ ∑ i ∈ range 16, freq i := by
  apply atLeast _ _ (by norm_num)
  norm_num [mu, sum_range_succ, Nat.factorial]

private theorem mass17 : 1 - (3872 / 10^8 : ℝ) ≤ ∑ i ∈ range 17, freq i := by
  apply atLeast _ _ (by norm_num)
  norm_num [mu, sum_range_succ, Nat.factorial]

private theorem freq_rec (i : ℕ) : ((i + 1 : ℕ) : ℝ) * freq (i + 1) = mu * freq i := by
  have h₁ : (0 : ℝ) < (i.factorial : ℝ) := by positivity
  have h₂ := Real.exp_pos mu
  unfold freq
  rw [Nat.factorial_succ, pow_succ, Nat.cast_mul]
  field_simp

private def single (i : ℕ) : ℝ := (i : ℝ) * freq i

private def dbl (i : ℕ) : ℝ := (i : ℝ) * (i - 1 : ℕ) * freq i

private theorem single_shift (n : ℕ) : ∑ i ∈ range (n+1), single i =
    mu * ∑ i ∈ range n, freq i := by
  rw [sum_range_succ', mul_sum]
  simp only [single, freq_rec, Nat.cast_zero, zero_mul, add_zero]

private theorem dbl_shift (n : ℕ) : ∑ i ∈ range (n+1), dbl i =
    mu * ∑ i ∈ range n, single i := by
  rw [sum_range_succ', mul_sum]
  have h (i : ℕ) : dbl (i+1) = mu * single i := by
    unfold dbl single
    rw [Nat.add_sub_cancel, mul_right_comm, freq_rec, mul_right_comm, mul_assoc]
  simp only [h]
  simp [dbl]

private theorem sum_single_le (n : ℕ) : ∑ i ∈ range n, single i ≤ mu := by
  cases n with
  | zero => simpa using mu_pos.le
  | succ n =>
    rw [single_shift]
    exact (mul_le_mul_of_nonneg_left (sum_freq_le _) mu_pos.le).trans (mul_one mu).le

private theorem sum_dbl_le (n : ℕ) : ∑ i ∈ range n, dbl i ≤ mu ^ 2 := by
  cases n with
  | zero => simpa using sq_nonneg mu
  | succ n =>
    rw [dbl_shift, sq]
    exact mul_le_mul_of_nonneg_left (sum_single_le _) mu_pos.le

private theorem sum_tail {f : ℕ → ℝ} {m b : ℝ} (h₀ : m - b ≤ ∑ i ∈ range 17, f i)
    {n : ℕ} (hn : 17 ≤ n) (h₁ : ∑ i ∈ range n, f i ≤ m) :
    ∑ i ∈ Ico 17 n, f i ≤ b := by
  rw [sum_Ico_eq_sub _ hn]
  linarith

private theorem tail_single {n : ℕ} (hn : 17 ≤ n) :
    ∑ i ∈ Ico 17 n, single i ≤ mu * (12753 / 10^8) := by
  apply sum_tail _ hn (sum_single_le n)
  rw [single_shift 16, ← mul_one_sub]
  exact mul_le_mul_of_nonneg_left mass16 mu_pos.le

private theorem tail_dbl {n : ℕ} (hn : 17 ≤ n) :
    ∑ i ∈ Ico 17 n, dbl i ≤ mu^2 * (39664 / 10^8) := by
  apply sum_tail _ hn (sum_dbl_le n)
  rw [dbl_shift 16, single_shift 15, ← mul_one_sub, ← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_left mass15 (sq_nonneg _)

private theorem tail_freq {n : ℕ} (hn : 17 ≤ n) :
    ∑ i ∈ Ico 17 n, freq i ≤ 3872 / 10^8 :=
  sum_tail mass17 hn (sum_freq_le n)

/-- Sum outside the stored square in a finite truncation. -/
def tailMass (n : ℕ) (g : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range n, if 16 < i ∨ 16 < j then g i j else 0

private theorem tailMass_le {n : ℕ} {g : ℕ → ℕ → ℝ}
    (hg : ∀ i j, 0 ≤ g i j) (hs : ∀ i j, g i j = g j i) :
    tailMass n g ≤ 2 * ∑ i ∈ Ico 17 n, ∑ j ∈ range n, g i j := by
  let f := fun i j => if 16 < i then g i j else 0
  have he : ∑ i ∈ range n, ∑ j ∈ range n, f i j =
      ∑ i ∈ Ico 17 n, ∑ j ∈ range n, g i j := by
    have hfilter : (range n).filter (fun i => 16 < i) = Ico 17 n := by
      ext i
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    rw [← hfilter, sum_filter]
    exact sum_congr rfl fun i _ => by by_cases hi : 16 < i <;> simp [f, hi]
  rw [← he, two_mul]
  conv_rhs =>
    rhs
    rw [sum_comm]
  unfold tailMass
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases hi : 16 < i <;> by_cases hj : 16 < j <;>
    simp [f, hi, hj, hs j i, hg i j]

-- First-moment tail outside the stored square, truncated at indices below `n ≥ 17`.
theorem tail_size {n : ℕ} (hn : 17 ≤ n) :
    tailMass n (fun i j => ((i : ℝ) + j) * (freq i * freq j)) ≤ 176 / 100000 := by
  apply (tailMass_le (fun i j => mul_nonneg (by positivity)
    (mul_nonneg (freq_nonneg i) (freq_nonneg j))) (by intros; ring)).trans
  have h (i j : ℕ) : ((i : ℝ) + j) * (freq i * freq j) =
      single i * freq j + freq i * single j := by unfold single; ring
  simp only [h, sum_add_distrib, ← mul_sum, ← sum_mul]
  have a := mul_le_mul (tail_single hn) (sum_freq_le n)
    (sum_nonneg fun i _ => freq_nonneg i) (mul_nonneg mu_pos.le (by norm_num))
  have b := mul_le_mul (tail_freq hn) (sum_single_le n)
    (sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (freq_nonneg i)) (by norm_num)
  exact (mul_le_mul_of_nonneg_left (add_le_add a b) (by norm_num : (0 : ℝ) ≤ 2)).trans
    (by norm_num [mu])

/-- Ordered pairs of distinct elements of an `i`-set, counted by `i.descFactorial 2`. -/
def falling (i : ℕ) : ℝ := (i : ℝ) * (i - 1 : ℕ)

-- Same-sign ordered-pair tail outside the stored square, truncated at indices below `n ≥ 17`.
theorem tail_same {n : ℕ} (hn : 17 ≤ n) :
    tailMass n (fun i j => (falling i + falling j) * (freq i * freq j)) ≤ 243 / 10000 := by
  apply (tailMass_le (fun i j => mul_nonneg (by unfold falling; positivity)
    (mul_nonneg (freq_nonneg i) (freq_nonneg j))) (by intros; ring)).trans
  have h (i j : ℕ) : (falling i + falling j) * (freq i * freq j) =
      dbl i * freq j + freq i * dbl j := by unfold falling dbl; ring
  simp only [h, sum_add_distrib, ← mul_sum, ← sum_mul]
  have a := mul_le_mul (tail_dbl hn) (sum_freq_le n)
    (sum_nonneg fun i _ => freq_nonneg i) (mul_nonneg (sq_nonneg _) (by norm_num))
  have b := mul_le_mul (tail_freq hn) (sum_dbl_le n)
    (sum_nonneg fun i _ => mul_nonneg (by positivity) (freq_nonneg i)) (by norm_num)
  exact (mul_le_mul_of_nonneg_left (add_le_add a b) (by norm_num : (0 : ℝ) ≤ 2)).trans
    (by norm_num [mu])

-- Product-moment tail outside the stored square, truncated at indices below `n ≥ 17`.
theorem tail_mixed {n : ℕ} (hn : 17 ≤ n) :
    tailMass n (fun i j => (i : ℝ) * j * (freq i * freq j)) ≤ 715 / 100000 := by
  apply (tailMass_le (fun i j => mul_nonneg (by positivity)
    (mul_nonneg (freq_nonneg i) (freq_nonneg j))) (by intros; ring)).trans
  have h (i j : ℕ) : (i : ℝ) * j * (freq i * freq j) = single i * single j := by unfold single; ring
  simp only [h, ← mul_sum, ← sum_mul]
  have a := mul_le_mul (tail_single hn) (sum_single_le n)
    (sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (freq_nonneg i))
    (mul_nonneg mu_pos.le (by norm_num))
  exact (mul_le_mul_of_nonneg_left a (by norm_num : (0 : ℝ) ≤ 2)).trans (by norm_num [mu])

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Rates
