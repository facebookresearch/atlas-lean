/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mass of a window around the middle binomial coefficient

The central coefficient has mass of order the inverse square root. The adjacent-coefficient
recurrence bounds the loss at every displacement out to one fifth of that square root.
-/

open Finset
namespace Nat

private theorem central_sq_lower {n : ℕ} (hn : 1 ≤ n) : 16 ^ n ≤ 4 * n * n.centralBinom ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    have he := congrArg (fun t : ℕ ↦ 4 * t ^ 2) (Nat.succ_mul_centralBinom_succ n)
    refine Nat.le_of_mul_le_mul_left (c := n + 1) ?_ (by omega)
    rw [pow_succ]
    have h := Nat.mul_le_mul_left (16 * (n + 1)) ih
    nlinarith only [he, h, Nat.zero_le (n.centralBinom ^ 2)]

private theorem central_lower_sqrt {n : ℕ} (hn : 1 ≤ n) :
    4 ^ n ≤ 2 * (n.sqrt + 1) * n.centralBinom := by
  have h := central_sq_lower hn
  have hs := Nat.lt_succ_sqrt n
  have hm := Nat.mul_le_mul_right (4 * n.centralBinom ^ 2) hs.le
  have hp : (4 ^ n) ^ 2 = 16 ^ n := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
  apply Nat.mul_self_le_mul_self_iff.mp
  nlinarith only [h, hm, hp]

private theorem offset_loss (n j : ℕ) (hj : j ≤ n) :
    (n + 1) * n.centralBinom ≤ (n + 1) * (2 * n).choose (n + j) + j ^ 2 * n.centralBinom := by
  induction j with
  | zero => simp [centralBinom]
  | succ j ih =>
    have hi := ih (by omega)
    have he := choose_succ_right_eq (2 * n) (n + j)
    have he' := congrArg ((2 * n).choose (n + j) * ·) (show 2 * n - (n + j) + j = n by omega)
    have ha := mul_le_mul_left (j + 1) (choose_le_centralBinom (n + j) n)
    have hb := mul_le_mul_left j (choose_le_centralBinom (n + j + 1) n)
    rw [show n + (j + 1) = n + j + 1 by omega]
    nlinarith only [hi, he, he', ha, hb]

private theorem near_center {n j : ℕ} (hj : 5 * j ≤ n.sqrt) :
    24 * n.centralBinom ≤ 25 * (2 * n).choose (n + j) := by
  have hsn := Nat.sqrt_le_self n
  have h := offset_loss n j (by omega)
  have hs := (Nat.pow_le_pow_left hj 2).trans (Nat.sqrt_le' n)
  have hm := Nat.mul_le_mul_right n.centralBinom hs
  refine Nat.le_of_mul_le_mul_left (c := n + 1) ?_ (by omega)
  nlinarith only [h, hm, Nat.zero_le n.centralBinom]

/-- Any interval of `⌊√n/10⌋+1` consecutive indices within `√n/5` of the middle of row `2n`
carries at least one twenty-fifth of the binomial mass, for every positive `n`. -/
public theorem choose_sum_center_window {n s : ℕ} (hn : 1 ≤ n)
    (hs : ∀ j ≤ n.sqrt / 10, 5 * ((s + j - n) + (n - (s + j))) ≤ n.sqrt) :
    4 ^ n ≤ 25 * ∑ j ∈ range (n.sqrt / 10 + 1), (2 * n).choose (s + j) := by
  have term (j) (hj : j ∈ range (n.sqrt / 10 + 1)) :
      24 * n.centralBinom ≤ 25 * (2 * n).choose (s + j) := by
    have hd := hs j (by have h := mem_range.mp hj; omega)
    by_cases h : n ≤ s + j
    · simpa only [Nat.add_sub_of_le h] using near_center (n := n) (j := s + j - n) (by omega)
    · have h' := near_center (n := n) (j := n - (s + j)) (by omega)
      have he : n + (n - (s + j)) = 2 * n - (s + j) := by omega
      rwa [he, choose_symm (by omega)] at h'
  have hl := Finset.sum_le_sum term
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_id, ← mul_sum] at hl
  have hlen := Nat.mul_le_mul_right n.centralBinom
    (show 2 * (n.sqrt + 1) ≤ (n.sqrt / 10 + 1) * 24 by omega)
  exact (central_lower_sqrt hn).trans (hlen.trans (by simpa only [mul_assoc] using hl))

end Nat
