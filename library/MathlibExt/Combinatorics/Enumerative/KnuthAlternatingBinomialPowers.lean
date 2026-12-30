/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An alternating binomial sum weighted by powers of two

Pascal's identity moves one degree from the power of two into an alternating
binomial transform. At degree zero the binomial theorem evaluates the sum:
only even indices survive. Reindexing gives the two parity cases.
-/

namespace MetaMathlibExt

open Finset

private def alternatingTransform (n : ℕ) (f : ℕ → ℚ) : ℚ :=
  ∑ k ∈ range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) * f k

private theorem alternatingTransform_succ (n : ℕ) (f : ℕ → ℚ) :
    alternatingTransform (n + 1) f =
      alternatingTransform n f - alternatingTransform n (fun k => f (k + 1)) := by
  have h := sum_choose_succ_mul (fun k _ => (-1 : ℚ) ^ k * f k) n
  simp only [pow_succ', neg_mul, one_mul, mul_neg, sum_neg_distrib, ← sub_eq_add_neg] at h
  simpa only [alternatingTransform, mul_assoc, mul_left_comm] using h

private def powerMoment (i : ℕ) : ℚ := (2 : ℚ) ^ i / (i + 1)

private def weightedSum (m n : ℕ) : ℚ :=
  alternatingTransform n (fun k => powerMoment (k + m))

private theorem weightedSum_succ (m n : ℕ) :
    weightedSum (m + 1) n = weightedSum m n - weightedSum m (n + 1) := by
  have h : weightedSum m (n + 1) = weightedSum m n - weightedSum (m + 1) n := by
    simpa only [weightedSum, Nat.add_right_comm _ 1 m, Nat.add_assoc] using
      alternatingTransform_succ n (fun k => powerMoment (k + m))
  linarith

private theorem weightedSum_transform (m n : ℕ) :
    weightedSum m n = alternatingTransform m (fun j => weightedSum 0 (j + n)) := by
  induction m generalizing n with
  | zero => simp [alternatingTransform]
  | succ m ih =>
    rw [weightedSum_succ, ih n, ih (n + 1), alternatingTransform_succ]
    simp only [Nat.add_right_comm _ 1 n, Nat.add_assoc]

private theorem weightedSum_zero (n : ℕ) :
    weightedSum 0 n = if Even n then 1 / ((n : ℚ) + 1) else 0 := by
  have hchoose (k : ℕ) : ((n : ℚ) + 1) * (n.choose k : ℚ) =
      ((n + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  have hbin := add_pow (-2 : ℚ) 1 (n + 1)
  rw [sum_range_succ'] at hbin
  have h : 2 * ((n : ℚ) + 1) * weightedSum 0 n = 1 + (-1) ^ n := by
    calc
      _ = -∑ k ∈ range (n + 1), (-2 : ℚ) ^ (k + 1) * ((n + 1).choose (k + 1) : ℚ) := by
        rw [weightedSum, alternatingTransform, mul_sum, ← sum_neg_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [eq_div_of_mul_eq (by positivity) (hchoose k).symm, Nat.add_zero, powerMoment,
          neg_pow (2 : ℚ)]
        field_simp
        ring
      _ = _ := by
        norm_num [pow_succ] at hbin ⊢
        linarith
  split_ifs with hn
  · rw [hn.neg_one_pow] at h
    field_simp
    linarith
  · rw [(Nat.not_even_iff_odd.mp hn).neg_one_pow] at h
    simpa [Nat.cast_add_one_ne_zero] using h

/-- **Alternating binomial sum of $2^{k+m}/(k+m+1)$.** For all natural numbers $m$ and $n$, the
rational number $S = \sum_{k=0}^{n} (-1)^k \binom{n}{k} \frac{2^{k+m}}{k+m+1}$ satisfies
$$S = \sum_{k=0}^{\lfloor m/2 \rfloor} \frac{\binom{m}{2k}}{2k+n+1}$$
when $n$ is even, and
$$S = -\sum_{k=1}^{\lfloor (m+1)/2 \rfloor} \frac{\binom{m}{2k-1}}{2k+n}$$
when $n$ is odd.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Proposition 2 (`integers-2026-A19-prop-2`). -/
public theorem sum_neg_one_pow_choose_two_pow_div_add_one (m n : ℕ) :
    ∑ k ∈ range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) * 2 ^ (k + m) / (k + m + 1) =
      if Even n then ∑ k ∈ range (m / 2 + 1), (m.choose (2 * k) : ℚ) / (2 * k + n + 1)
      else -∑ k ∈ Icc 1 ((m + 1) / 2), (m.choose (2 * k - 1) : ℚ) / (2 * k + n) := by
  have hleft : (∑ k ∈ range (n + 1),
      (-1 : ℚ) ^ k * (n.choose k : ℚ) * 2 ^ (k + m) / (k + m + 1)) = weightedSum m n := by
    simp only [weightedSum, alternatingTransform, powerMoment, Nat.cast_add, mul_div_assoc]
  rw [hleft, weightedSum_transform]
  simp only [alternatingTransform, weightedSum_zero, mul_ite, mul_zero, ← sum_filter]
  split_ifs with hn
  · refine (sum_nbij' (2 * ·) (· / 2) ?_ ?_ ?_ ?_ fun k _ => ?_).symm
    pick_goal 5
    · simp [div_eq_mul_inv]
    all_goals
      simp only [mem_filter, mem_range, Nat.even_iff] at *
      omega
  · rw [← sum_neg_distrib]
    refine (sum_nbij' (2 * · - 1) (fun j => (j + 1) / 2) ?_ ?_ ?_ ?_ fun k hk => ?_).symm
    pick_goal 5
    · have hlo := (mem_Icc.mp hk).1
      have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
      have hcast : ((2 * k - 1 + n : ℕ) : ℚ) + 1 = 2 * k + n := by
        exact_mod_cast (show 2 * k - 1 + n + 1 = 2 * k + n by omega)
      rw [hodd.neg_one_pow, hcast]
      ring
    all_goals
      simp only [mem_filter, mem_range, mem_Icc, Nat.even_iff] at *
      omega

end MetaMathlibExt
