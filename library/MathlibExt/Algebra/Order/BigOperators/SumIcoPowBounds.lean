/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds on sums of powers over integer intervals

In a linearly ordered field `K`:

* `Finset.sum_Ico_pow_le`: for `a ≤ b`,
  `∑_{v ∈ [a, b)} v ^ k ≤ (b ^ (k + 1) - a ^ (k + 1)) / (k + 1)`,
  since `(k + 1) v ^ k ≤ (v + 1) ^ (k + 1) - v ^ (k + 1)` telescopes.
* `Finset.sum_Ico_div_sub_le`, `Finset.sum_Ico_div_sq_sub_le`: the sums with step `1 / q` of
  `t - x₀`, and for `0 ≤ x₀` of `t ^ 2 - x₀ ^ 2`, at the points `t = v / q` of
  `[a / q, b / q) ⊆ [x₀, B]` are at most the integrals `(B - x₀) ^ 2 / 2` and
  `(B - x₀) ^ 2 (B + 2 x₀) / 3` of these functions over `[x₀, B]`.
-/

@[expose] public section

namespace Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- For `a ≤ b`, `∑_{v ∈ [a, b)} v ^ k ≤ (b ^ (k + 1) - a ^ (k + 1)) / (k + 1)`. -/
theorem sum_Ico_pow_le (a b k : ℕ) (hab : a ≤ b) :
    ∑ v ∈ Finset.Ico a b, (v : K) ^ k ≤
      ((b : K) ^ (k + 1) - (a : K) ^ (k + 1)) / ((k + 1 : ℕ) : K) := by
  have hkpos : (0 : K) < ((k + 1 : ℕ) : K) := by positivity
  rw [le_div_iff₀ hkpos, Finset.sum_mul]
  have hstep : ∀ v : ℕ, (v : K) ^ k * ((k + 1 : ℕ) : K) ≤
      ((v + 1 : ℕ) : K) ^ (k + 1) - (v : K) ^ (k + 1) := by
    intro v
    have hbin : ((v : K) + 1) ^ (k + 1) =
        ∑ j ∈ Finset.range (k + 2), (v : K) ^ j * ((k + 1).choose j : K) := by
      simpa using add_pow (v : K) (1 : K) (k + 1)
    have hsplit : ∑ j ∈ Finset.range (k + 2), (v : K) ^ j * ((k + 1).choose j : K) =
        (∑ j ∈ Finset.range k, (v : K) ^ j * ((k + 1).choose j : K)) +
          (v : K) ^ k * ((k + 1).choose k : K) +
          (v : K) ^ (k + 1) * ((k + 1).choose (k + 1) : K) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hnn : 0 ≤ ∑ j ∈ Finset.range k, (v : K) ^ j * ((k + 1).choose j : K) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hc1 : (k + 1).choose k = k + 1 := by simp [Nat.choose_succ_self_right]
    have hc2 : (k + 1).choose (k + 1) = 1 := Nat.choose_self (k + 1)
    push_cast at hbin ⊢
    rw [hbin, hsplit, hc1, hc2]
    push_cast
    linarith
  have htel : ∑ v ∈ Finset.Ico a b, (((v + 1 : ℕ) : K) ^ (k + 1) - (v : K) ^ (k + 1)) =
      (b : K) ^ (k + 1) - (a : K) ^ (k + 1) := by
    have h1 := Finset.sum_range_sub (fun v => (v : K) ^ (k + 1)) b
    have h2 := Finset.sum_range_sub (fun v => (v : K) ^ (k + 1)) a
    rw [← Nat.Ico_zero_eq_range] at h1 h2
    have hcon := Finset.sum_Ico_consecutive
      (f := fun v => ((v + 1 : ℕ) : K) ^ (k + 1) - (v : K) ^ (k + 1)) (Nat.zero_le a) hab
    linarith
  exact le_trans (Finset.sum_le_sum fun v _ => hstep v) (le_of_eq htel)

/-- If `x₀ ≤ a/q` and `b/q ≤ B`, then `(∑_{v ∈ [a, b)} (v/q - x₀)) / q ≤ (B - x₀) ^ 2 / 2`. -/
theorem sum_Ico_div_sub_le (q a b : ℕ) {x0 B : K} (ha : x0 ≤ (a : K) / (q : K))
    (hb : (b : K) / (q : K) ≤ B) :
    (∑ v ∈ Finset.Ico a b, ((v : K) / q - x0)) / q ≤ (B - x0) ^ 2 / 2 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [Nat.cast_zero, div_zero]
    positivity
  rcases lt_or_ge b a with hba | hab
  · rw [Finset.Ico_eq_empty_of_le hba.le, Finset.sum_empty, zero_div]
    positivity
  have hqR : (0 : K) < (q : K) := Nat.cast_pos.mpr hq
  set α := (a : K) / (q : K)
  set β := (b : K) / (q : K)
  have hαβ : α ≤ β := div_le_div_of_nonneg_right (by exact_mod_cast hab) (le_of_lt hqR)
  have hs1 : ∑ v ∈ Finset.Ico a b, (v : K) ≤ ((b : K) ^ 2 - (a : K) ^ 2) / 2 := by
    simpa using sum_Ico_pow_le a b 1 hab
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hpull1 : ∑ v ∈ Finset.Ico a b, (v : K) / q = (∑ v ∈ Finset.Ico a b, (v : K)) / q := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [hpull1]
  have hba : ((b - a : ℕ) : K) / (q : K) = β - α := by
    rw [Nat.cast_sub hab, sub_div]
  have hs1' : (∑ v ∈ Finset.Ico a b, (v : K)) / ((q : K) * (q : K)) ≤ (β ^ 2 - α ^ 2) / 2 := by
    have : (β ^ 2 - α ^ 2) / 2 = (((b : K) ^ 2 - (a : K) ^ 2) / 2) / ((q : K) * (q : K)) := by
      simp only [α, β]; field_simp
    rw [this]
    exact div_le_div_of_nonneg_right hs1 (by positivity)
  have hdiv : ((∑ v ∈ Finset.Ico a b, (v : K)) / q - ((b - a : ℕ) : K) * x0) / q ≤
      (β ^ 2 - α ^ 2) / 2 - (β - α) * x0 := by
    rw [sub_div, div_div, mul_div_right_comm, hba]; linarith
  have hmono : (β ^ 2 - α ^ 2) / 2 - (β - α) * x0 ≤ (B - x0) ^ 2 / 2 := by
    have hdiff : (B - x0) ^ 2 / 2 - ((β ^ 2 - α ^ 2) / 2 - (β - α) * x0) =
        ((B - β) * (B + β - 2 * x0) + (α - x0) ^ 2) / 2 := by ring
    have ht1 : 0 ≤ (B - β) * (B + β - 2 * x0) := mul_nonneg (by linarith) (by linarith)
    have ht2 : 0 ≤ (α - x0) ^ 2 := sq_nonneg _
    linarith
  exact le_trans hdiv hmono

/-- If `0 ≤ x₀ ≤ a/q`, `b/q ≤ B`: `(∑_{v ∈ [a, b)} ((v/q)² - x₀²)) / q ≤ (B-x₀)² (B+2x₀) / 3`. -/
theorem sum_Ico_div_sq_sub_le (q a b : ℕ) {x0 B : K} (hx0 : 0 ≤ x0)
    (ha : x0 ≤ (a : K) / (q : K)) (hb : (b : K) / (q : K) ≤ B) :
    (∑ v ∈ Finset.Ico a b, (((v : K) / q) ^ 2 - x0 ^ 2)) / q ≤ (B - x0) ^ 2 * (B + 2 * x0) / 3 := by
  have hB : 0 ≤ B := le_trans (by positivity) hb
  have hrhs : 0 ≤ (B - x0) ^ 2 * (B + 2 * x0) / 3 :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [Nat.cast_zero, div_zero]
    exact hrhs
  rcases lt_or_ge b a with hba | hab
  · rw [Finset.Ico_eq_empty_of_le hba.le, Finset.sum_empty, zero_div]
    exact hrhs
  have hqR : (0 : K) < (q : K) := Nat.cast_pos.mpr hq
  set α := (a : K) / (q : K)
  set β := (b : K) / (q : K)
  have hαβ : α ≤ β := div_le_div_of_nonneg_right (by exact_mod_cast hab) (le_of_lt hqR)
  have hs2 : ∑ v ∈ Finset.Ico a b, (v : K) ^ 2 ≤ ((b : K) ^ 3 - (a : K) ^ 3) / 3 := by
    simpa using sum_Ico_pow_le a b 2 hab
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hpull : ∑ v ∈ Finset.Ico a b, ((v : K) / q) ^ 2 =
      (∑ v ∈ Finset.Ico a b, (v : K) ^ 2) / (q : K) ^ 2 := by
    simp_rw [div_pow, div_eq_mul_inv, ← Finset.sum_mul]
  rw [hpull]
  have hba : ((b - a : ℕ) : K) / (q : K) = β - α := by
    rw [Nat.cast_sub hab, sub_div]
  have hs2' : (∑ v ∈ Finset.Ico a b, (v : K) ^ 2) / ((q : K) ^ 2 * (q : K)) ≤
      (β ^ 3 - α ^ 3) / 3 := by
    have : (β ^ 3 - α ^ 3) / 3 =
        (((b : K) ^ 3 - (a : K) ^ 3) / 3) / ((q : K) ^ 2 * (q : K)) := by
      simp only [α, β]; field_simp
    rw [this]
    exact div_le_div_of_nonneg_right hs2 (by positivity)
  have hdiv : ((∑ v ∈ Finset.Ico a b, (v : K) ^ 2) / (q : K) ^ 2 -
      ((b - a : ℕ) : K) * x0 ^ 2) / q ≤ (β ^ 3 - α ^ 3) / 3 - (β - α) * x0 ^ 2 := by
    rw [sub_div, div_div, mul_div_right_comm, hba]; linarith
  have hmono : (β ^ 3 - α ^ 3) / 3 - (β - α) * x0 ^ 2 ≤ (B - x0) ^ 2 * (B + 2 * x0) / 3 := by
    have hdiff : (B - x0) ^ 2 * (B + 2 * x0) / 3 - ((β ^ 3 - α ^ 3) / 3 - (β - α) * x0 ^ 2) =
        ((B - β) * ((B - x0) * (B + x0) + (B * β - x0 ^ 2) + (β - x0) * (β + x0)) +
          (α - x0) ^ 2 * (α + 2 * x0)) / 3 := by ring
    have hBβ : x0 ^ 2 ≤ B * β := by
      have h1 : x0 ≤ B := by linarith
      have h2 : x0 ≤ β := by linarith
      rw [sq]; exact mul_le_mul h1 h2 hx0 (by linarith)
    have ht1 : 0 ≤ (B - β) * ((B - x0) * (B + x0) + (B * β - x0 ^ 2) + (β - x0) * (β + x0)) :=
      mul_nonneg (by linarith) (add_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith))
        (by linarith)) (mul_nonneg (by linarith) (by linarith)))
    have ht2 : 0 ≤ (α - x0) ^ 2 * (α + 2 * x0) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  exact le_trans hdiv hmono

end Finset
