/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Basic

/-! # Bounds on a sum of squares in a column of Pascal's triangle -/

open Finset

namespace Real

-- Increase the lower index while keeping the last row n fixed.
private theorem choose_sq_mul_le_pow {n h : ℕ} (hh : h ≤ n) :
    (n.choose h : ℝ) ^ 2 * (n + 1 + (h : ℝ)) ≤
      (((n : ℝ) + 1) ^ 2 / 3) ^ h * (n + 1) * (2 * h + 1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hn := Nat.le_of_succ_le hh
    have hratio : (n.choose (h + 1) : ℝ) * (h + 1) = (n.choose h : ℝ) * (n - (h : ℝ)) := by
      simpa only [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_add, Nat.cast_one] using
        congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n h)
    have hnonneg : 0 ≤ (n : ℝ) - h := sub_nonneg.mpr (by exact_mod_cast hn)
    have hprod : ((n : ℝ) - h) ^ 2 * (n + 1 + ((h : ℝ) + 1)) ≤
        (n + 1 + (h : ℝ)) * ((n : ℝ) + 1) ^ 2 := by
      rw [sq, mul_assoc]
      apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
      linarith only [sq_nonneg ((h : ℝ) + 1)]
    have hfactor : 3 * (2 * (h : ℝ) + 1) ≤ (2 * ((h : ℝ) + 1) + 1) * ((h : ℝ) + 1) ^ 2 := by
      linarith only [show 0 ≤ (h : ℝ) * (2 * h ^ 2 + 7 * h + 2) by positivity]
    rw [Nat.cast_succ, pow_succ _ h]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < ((h : ℝ) + 1) ^ 2)
    calc
      _ = ((n.choose (h + 1) : ℝ) * (h + 1)) ^ 2 * (n + 1 + ((h : ℝ) + 1)) := by ring
      _ = (n.choose h : ℝ) ^ 2 * (((n : ℝ) - h) ^ 2 * (n + 1 + ((h : ℝ) + 1))) := by
        rw [hratio, mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod (sq_nonneg (n.choose h : ℝ))
      _ = (n.choose h : ℝ) ^ 2 * (n + 1 + (h : ℝ)) * ((n : ℝ) + 1) ^ 2 := by rw [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (ih hn) (sq_nonneg ((n : ℝ) + 1))
      _ = (((n : ℝ) + 1) ^ 2 / 3) ^ h * (n + 1) * (((n : ℝ) + 1) ^ 2 / 3) *
          (3 * (2 * h + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfactor (by positivity)
      _ = _ := by ring

-- Append the last entry to the column, starting from the diagonal entry 1.
private theorem sum_choose_sq_mul_le {n h : ℕ} (hh : h ≤ n) :
    (∑ i ∈ Ico h (n + 1), (i.choose h : ℝ) ^ 2) * (2 * h + 1) ≤
      (n.choose h : ℝ) ^ 2 * (n + 1 + (h : ℝ)) := by
  induction n, hh using Nat.le_induction with
  | base => simp [two_mul, add_right_comm]
  | succ n hn ih =>
    have hle : h ≤ n + 1 := Nat.le_succ_of_le hn
    have hratio : (n.choose h : ℝ) * (n + 1) = ((n + 1).choose h : ℝ) * (n + 1 - (h : ℝ)) := by
      simpa only [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one] using
        congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq n h)
    have hnonneg : 0 ≤ (n : ℝ) + 1 - h := sub_nonneg.mpr (by exact_mod_cast hle)
    have hstep : (n.choose h : ℝ) ^ 2 * (n + 1 + (h : ℝ)) ≤
        ((n + 1).choose h : ℝ) ^ 2 * (n + 1 - (h : ℝ)) := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < ((n : ℝ) + 1) ^ 2)
      calc
        _ = ((n.choose h : ℝ) * (n + 1)) ^ 2 * (n + 1 + (h : ℝ)) := by ring
        _ = ((n + 1).choose h : ℝ) ^ 2 * (n + 1 - (h : ℝ)) *
            (((n : ℝ) + 1) ^ 2 - (h : ℝ) ^ 2) := by rw [hratio]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) hnonneg)
    rw [sum_Ico_succ_top hle, add_mul, Nat.cast_add, Nat.cast_one]
    exact (add_le_add_left (ih.trans hstep) _).trans_eq (by ring)

/-- For integers $r \ge 1$ and $0 \le h \le r-1$, the square root of the sum of squares
in column $h$ of Pascal's triangle through row $r-1$ satisfies

$$
\sqrt{\sum_{i=h}^{r-1} \binom{i}{h}^2}
\le \binom{r-1}{h}\sqrt{\frac{r+h}{2h+1}}
\le \left(\frac{r}{\sqrt{3}}\right)^h\sqrt{r}.
$$

Source: [P. Escorcielo and D. Perrucci, *On the Davenport–Mahler bound*
(Lemma 7, p. 3)][escorcielo2016davenportv1] (not read; unverified).

Source: [P. Escorcielo and D. Perrucci, *On the Davenport–Mahler bound*
(journal edition, pp. 72–81)][escorcielo2017davenport] (not read; unverified). -/
public theorem sqrt_sum_choose_sq_le {r h : ℕ} (hr : 1 ≤ r) (hh : h ≤ r - 1) :
    √(∑ i ∈ Ico h r, (i.choose h : ℝ) ^ 2) ≤
        ((r - 1).choose h : ℝ) * √(((r : ℝ) + h) / (2 * h + 1)) ∧
      ((r - 1).choose h : ℝ) * √(((r : ℝ) + h) / (2 * h + 1)) ≤
        ((r : ℝ) / √3) ^ h * √r := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  rw [Nat.succ_sub_one] at hh
  rw [Nat.succ_sub_one, Nat.cast_succ]
  constructor
  · rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt (by positivity), ← mul_div_assoc,
      le_div_iff₀ (by positivity)]
    exact sum_choose_sq_mul_le hh
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, sq_sqrt (by positivity), ← mul_div_assoc, mul_pow, sq_sqrt (by positivity),
      pow_right_comm, div_pow, sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
    exact choose_sq_mul_le_pow hh

end Real
