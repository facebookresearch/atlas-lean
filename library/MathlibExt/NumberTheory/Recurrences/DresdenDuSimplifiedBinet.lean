/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section

namespace MetaMathlibExt

/-- The dominant root exceeds 1: from `α ^ k = ∑ i ∈ range k, α ^ i`, the sum
contains the terms `1` and `α`, so `α ^ k > 1`, forcing `α > 1`. -/
private theorem alpha_gt_one (k : ℕ) (hk : 2 ≤ k) (α : ℝ) (hαpos : 0 < α)
    (hαroot : α ^ k = ∑ i ∈ Finset.range k, α ^ i) : 1 < α := by
  by_contra h
  push Not at h
  have hpow : α ^ k ≤ 1 := by
    calc α ^ k ≤ 1 ^ k := by
          apply pow_le_pow_left₀ hαpos.le h k
      _ = 1 := one_pow k
  have hsum : (1 : ℝ) < ∑ i ∈ Finset.range k, α ^ i := by
    have h01 : ({0, 1} : Finset ℕ) ⊆ Finset.range k := by
      intro x hx
      simp at hx
      simp
      omega
    have hnn : ∀ i ∈ Finset.range k, i ∉ ({0, 1} : Finset ℕ) → (0 : ℝ) ≤ α ^ i := by
      intro i _ _
      exact pow_nonneg hαpos.le i
    have hle := Finset.sum_le_sum_of_subset_of_nonneg h01 hnn
    have hval : ∑ i ∈ ({0, 1} : Finset ℕ), α ^ i = 1 + α := by simp
    linarith
  linarith [hαroot]

/-- Key algebraic identity: the geometric-sum formula turns `hαroot` into
`α ^ k * (2 - α) = 1`. -/
private theorem alpha_key_identity (k : ℕ) (α : ℝ) (hα1 : 1 < α)
    (hαroot : α ^ k = ∑ i ∈ Finset.range k, α ^ i) :
    α ^ k * (2 - α) = 1 := by
  have hne : α - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα1)
  have hgeom := geom_sum_mul (α : ℝ) k
  rw [← hαroot] at hgeom
  have h2 : α ^ k * (α - 2) = -1 := by linarith
  linarith

/-- The dominant root is below 2, since `α ^ k > 0` and `α ^ k * (2 - α) = 1`. -/
private theorem alpha_lt_two (k : ℕ) (α : ℝ) (hαpos : 0 < α)
    (hkey : α ^ k * (2 - α) = 1) : α < 2 := by
  by_contra h
  push Not at h
  have hpow : (0 : ℝ) < α ^ k := pow_pos hαpos k
  have hle : α ^ k * (2 - α) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos hpow.le
    linarith
  linarith

/-- The root sum is strictly larger than `k`, since its `i = 1` term is larger than 1. -/
private theorem ddb_alpha_pow_gt (k : ℕ) (hk : 2 ≤ k) (α : ℝ) (hα1 : 1 < α)
    (hαroot : α ^ k = ∑ i ∈ Finset.range k, α ^ i) : (k : ℝ) < α ^ k := by
  rw [hαroot]
  calc
    (k : ℝ) = ∑ _i ∈ Finset.range k, (1 : ℝ) := by simp
    _ < ∑ i ∈ Finset.range k, α ^ i := by
      apply Finset.sum_lt_sum
      · intro i _
        exact one_le_pow₀ hα1.le
      · refine ⟨1, by simp; omega, ?_⟩
        simpa using hα1

/-- A lower bound tailored to the initial error at index zero. -/
private theorem ddb_alpha_pow_pred_gt (k : ℕ) (hk : 2 ≤ k) (α : ℝ) (hα1 : 1 < α)
    (hαroot : α ^ k = ∑ i ∈ Finset.range k, α ^ i) :
    ((k : ℝ) + 1) / 2 < α ^ (k - 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · simp only [Nat.cast_ofNat, Nat.reduceSubDiff, pow_one]
    have hroot : α ^ 2 = α + 1 := by simpa using hαroot
    by_contra h
    push Not at h
    have hmul := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ α by linarith)
    nlinarith
  · have hsum : 1 + ((k : ℝ) - 1) * α ≤ α ^ k := by
      have hsplit : ∑ i ∈ Finset.range k, α ^ i =
          (∑ i ∈ Finset.range (k - 1), α ^ (i + 1)) + 1 := by
        rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ']
        simp
      rw [hαroot, hsplit]
      have hs : ∑ _i ∈ Finset.range (k - 1), α ≤
          ∑ i ∈ Finset.range (k - 1), α ^ (i + 1) := by
        apply Finset.sum_le_sum
        intro i _
        simpa using pow_le_pow_right₀ hα1.le (show 1 ≤ i + 1 by omega)
      calc
        1 + ((k : ℝ) - 1) * α = (∑ _i ∈ Finset.range (k - 1), α) + 1 := by
          simp [Nat.cast_sub (show 1 ≤ k by omega), add_comm]
        _ ≤ (∑ i ∈ Finset.range (k - 1), α ^ (i + 1)) + 1 :=
          by simpa [add_comm] using add_le_add_right hs 1
    have hpow := pow_sub_one_mul (show k ≠ 0 by omega) α
    have hk3r : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
    have hnonneg : 0 ≤ ((k : ℝ) - 3) * α :=
      mul_nonneg (sub_nonneg.mpr hk3r) (by linarith)
    nlinarith

/-- The Binet coefficient denominator is positive: from `α ^ k * (2 - α) = 1`,
`2 - α = 1 / α ^ k`, and `(k + 1) / α ^ k ≤ (k + 1) / k ≤ 3 / 2 < 2`. -/
private theorem denom_pos (k : ℕ) (hk : 2 ≤ k) (α : ℝ) (hα1 : 1 < α)
    (hkey : α ^ k * (2 - α) = 1) (hge : (k : ℝ) ≤ α ^ k) :
    0 < 2 + ((k : ℝ) + 1) * (α - 2) := by
  have hαk : (0 : ℝ) < α ^ k := by positivity
  have h21 : (2 : ℝ) - α = 1 / α ^ k := by
    field_simp
    linarith [hkey]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : ((k : ℝ) + 1) / α ^ k ≤ 3 / 2 := by
    rw [div_le_iff₀ hαk]
    nlinarith [hge, hk2]
  have hbound : ((k : ℝ) + 1) * (2 - α) < 2 := by
    rw [h21, mul_one_div]
    linarith
  linarith

/-- The Binet coefficient `c = (α - 1) / (2 + (k + 1) * (α - 2))` is positive. -/
private theorem c_pos (k : ℕ) (α : ℝ) (hα1 : 1 < α)
    (hden : 0 < 2 + ((k : ℝ) + 1) * (α - 2)) :
    0 < (α - 1) / (2 + ((k : ℝ) + 1) * (α - 2)) := by
  apply div_pos _ hden
  linarith

/-- The dominant coefficient is larger than one half. -/
private theorem ddb_c_gt_half (k : ℕ) (hk : 2 ≤ k) (α : ℝ) (hαlt : α < 2)
    (hden : 0 < 2 + ((k : ℝ) + 1) * (α - 2)) :
    (1 : ℝ) / 2 < (α - 1) / (2 + ((k : ℝ) + 1) * (α - 2)) := by
  rw [lt_div_iff₀ hden]
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hprod : 0 < ((k : ℝ) - 1) * (2 - α) :=
    mul_pos (sub_pos.mpr hk1) (sub_pos.mpr hαlt)
  nlinarith

/-- The dominant coefficient is smaller than one. -/
private theorem ddb_c_lt_one (k : ℕ) (α : ℝ) (hαlt : α < 2)
    (hkey : α ^ k * (2 - α) = 1) (hpow : (k : ℝ) < α ^ k)
    (hden : 0 < 2 + ((k : ℝ) + 1) * (α - 2)) :
    (α - 1) / (2 + ((k : ℝ) + 1) * (α - 2)) < 1 := by
  rw [div_lt_iff₀ hden]
  have hmul : (k : ℝ) * (2 - α) < α ^ k * (2 - α) :=
    mul_lt_mul_of_pos_right hpow (sub_pos.mpr hαlt)
  rw [hkey] at hmul
  nlinarith

/-- The initial Binet term at index zero is smaller than one half. -/
private theorem ddb_c_div_alpha_lt_half (k : ℕ) (hk : 2 ≤ k) (α : ℝ)
    (hαpos : 0 < α) (hαlt : α < 2) (hkey : α ^ k * (2 - α) = 1)
    (hpred : ((k : ℝ) + 1) / 2 < α ^ (k - 1))
    (hden : 0 < 2 + ((k : ℝ) + 1) * (α - 2)) :
    ((α - 1) / (2 + ((k : ℝ) + 1) * (α - 2))) / α < 1 / 2 := by
  rw [div_lt_iff₀ hαpos, div_lt_iff₀ hden]
  have hpred' : (k : ℝ) + 1 < 2 * α ^ (k - 1) := by linarith
  have hmul := mul_lt_mul_of_pos_right hpred' (mul_pos hαpos (sub_pos.mpr hαlt))
  have hpow := pow_sub_one_mul (show k ≠ 0 by omega) α
  nlinarith

/-- The root identity in reciprocal-power form. -/
private theorem ddb_zpow_neg_k (k : ℕ) (α : ℝ) (hαpos : 0 < α)
    (hkey : α ^ k * (2 - α) = 1) : α ^ (-(k : ℤ)) = 2 - α := by
  rw [zpow_neg, zpow_natCast]
  have hpowne : α ^ k ≠ 0 := pow_ne_zero k (ne_of_gt hαpos)
  field_simp
  nlinarith

/-- Positive left-eigenvector weights for the `k`-step recurrence. -/
private noncomputable def ddb_weight (k : ℕ) (α : ℝ) (i : ℕ) : ℝ :=
  1 - α ^ ((i : ℤ) - (k : ℤ))

/-- Every recurrence weight in the range `0, …, k-1` is positive. -/
private theorem ddb_weight_pos (k : ℕ) (α : ℝ) (hα1 : 1 < α) (i : ℕ) (hi : i < k) :
    0 < ddb_weight k α i := by
  have hpow : α ^ ((i : ℤ) - (k : ℤ)) < 1 :=
    (zpow_lt_one_iff_right₀ hα1).2 (by omega)
  unfold ddb_weight
  linarith

/-- The first recurrence weight is `α - 1`. -/
private theorem ddb_weight_zero (k : ℕ) (α : ℝ) (hneg : α ^ (-(k : ℤ)) = 2 - α) :
    ddb_weight k α 0 = α - 1 := by
  simp only [ddb_weight, Nat.cast_zero, zero_sub]
  rw [hneg]
  ring

/-- Consecutive recurrence weights satisfy the left-eigenvector relation. -/
private theorem ddb_weight_succ (k i : ℕ) (α : ℝ) (hαne : α ≠ 0) :
    ddb_weight k α (i + 1) + (α - 1) = α * ddb_weight k α i := by
  have hexp : ((i + 1 : ℕ) : ℤ) - (k : ℤ) = ((i : ℤ) - (k : ℤ)) + 1 := by
    push_cast
    ring
  unfold ddb_weight
  rw [hexp, zpow_add₀ hαne]
  norm_num
  ring

/-- Multiplying a weight by its matching reciprocal power makes the sum telescope. -/
private theorem ddb_weight_mul_zpow (k i : ℕ) (α : ℝ) (hαne : α ≠ 0) :
    ddb_weight k α i * α ^ (-(i : ℤ)) =
      α ^ (-(i : ℤ)) - α ^ (-(k : ℤ)) := by
  have hexp : ((i : ℤ) - (k : ℤ)) + (-(i : ℤ)) = -(k : ℤ) := by ring
  have hpow : α ^ ((i : ℤ) - (k : ℤ)) * α ^ (-(i : ℤ)) = α ^ (-(k : ℤ)) := by
    rw [← zpow_add₀ hαne, hexp]
  unfold ddb_weight
  rw [sub_mul, one_mul, hpow]

/-- Dividing the root equation by `α^(k-1)` gives the reciprocal-power sum. -/
private theorem ddb_sum_reciprocal_powers (k : ℕ) (hk : 1 ≤ k) (α : ℝ)
    (hαne : α ≠ 0) (hαroot : α ^ k = ∑ i ∈ Finset.range k, α ^ i) :
    ∑ i ∈ Finset.range k, α ^ (-(i : ℤ)) = α := by
  have hpowne : α ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hαne
  apply mul_left_cancel₀ hpowne (a := α ^ (k - 1))
  calc
    α ^ (k - 1) * ∑ i ∈ Finset.range k, α ^ (-(i : ℤ)) =
        ∑ i ∈ Finset.range k, α ^ (((k - 1 - i : ℕ) : ℤ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      have hbase : (α ^ (k - 1) : ℝ) = α ^ (((k - 1 : ℕ) : ℤ)) := by simp
      rw [hbase, ← zpow_add₀ hαne]
      congr 1
      omega
    _ = ∑ j ∈ Finset.range k, α ^ (((j : ℕ) : ℤ)) := by
      simpa using Finset.sum_range_reflect (fun j => α ^ (((j : ℕ) : ℤ))) k
    _ = α ^ k := by simpa using hαroot.symm
    _ = α ^ (k - 1) * α := (pow_sub_one_mul (show k ≠ 0 by omega) α).symm

/-- The weighted initial-window normalization is exactly the Binet denominator. -/
private theorem ddb_weight_normalization (k : ℕ) (hk : 1 ≤ k) (α : ℝ)
    (hαne : α ≠ 0) (hneg : α ^ (-(k : ℤ)) = 2 - α)
    (hαroot : α ^ k = ∑ i ∈ Finset.range k, α ^ i) :
    ∑ i ∈ Finset.range k, ddb_weight k α i * α ^ (-(i : ℤ)) =
      2 + ((k : ℝ) + 1) * (α - 2) := by
  rw [Finset.sum_congr rfl fun i _ => ddb_weight_mul_zpow k i α hαne]
  rw [Finset.sum_sub_distrib, ddb_sum_reciprocal_powers k hk α hαne hαroot]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hneg]
  ring

/-- At the next index the recurrence sums the window ending at `n`. -/
private theorem ddb_recurrence_succ (k : ℕ) (e : ℤ → ℝ)
    (hrec : ∀ n : ℤ, 1 < n → e n = ∑ i ∈ Finset.range k, e (n - 1 - (i : ℤ)))
    (n : ℤ) (hn : 1 ≤ n) : e (n + 1) = ∑ i ∈ Finset.range k, e (n - (i : ℤ)) := by
  simpa only [add_sub_cancel_right] using hrec (n + 1) (by omega)

/-- Splitting a window of length `k + 1` at either end shifts its weights by one. -/
private theorem ddb_window_shift (k : ℕ) (w : ℕ → ℝ) (e : ℤ → ℝ) (n : ℤ) :
    (∑ i ∈ Finset.range k, w i * e (n - (i : ℤ))) + w k * e (n - (k : ℤ)) =
      (∑ i ∈ Finset.range k, w (i + 1) * e (n - 1 - (i : ℤ))) + w 0 * e n := by
  rw [← Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm (i : ℤ), ← sub_sub]

/-- Subtracting consecutive `k`-term recurrences gives a two-term update. -/
private theorem ddb_recurrence_step (k : ℕ) (e : ℤ → ℝ)
    (hrec : ∀ n : ℤ, 1 < n → e n = ∑ i ∈ Finset.range k, e (n - 1 - (i : ℤ)))
    (n : ℤ) (hn : 2 ≤ n) : e (n + 1) = 2 * e n - e (n - (k : ℤ)) := by
  have h := ddb_window_shift k (fun _ => 1) e n
  simp only [one_mul, ← hrec n (by omega), ← ddb_recurrence_succ k e hrec n (by omega)] at h
  rw [eq_sub_iff_add_eq, two_mul]
  exact h

/-- The weighted error functional is multiplied by `α` at each recurrence step. -/
private theorem ddb_weighted_sum_step (k : ℕ) (α : ℝ) (hαne : α ≠ 0)
    (hneg : α ^ (-(k : ℤ)) = 2 - α) (e : ℤ → ℝ)
    (hrec : ∀ n : ℤ, 1 < n → e n = ∑ i ∈ Finset.range k, e (n - 1 - (i : ℤ)))
    (n : ℤ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range k, ddb_weight k α i * e (n + 1 - (i : ℤ)) =
      α * ∑ i ∈ Finset.range k, ddb_weight k α i * e (n - (i : ℤ)) := by
  have h := ddb_window_shift k (ddb_weight k α) e (n + 1)
  have hend : ddb_weight k α k = 0 := by simp [ddb_weight]
  rw [hend, zero_mul, add_zero, add_sub_cancel_right, ddb_weight_zero k α hneg,
    ddb_recurrence_succ k e hrec n hn, Finset.mul_sum, ← Finset.sum_add_distrib] at h
  rw [h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_mul, ddb_weight_succ k i α hαne, mul_assoc]

/-- A zero weighted functional stays zero at every later index. -/
private theorem ddb_weighted_sum_zero (k : ℕ) (α : ℝ) (hαne : α ≠ 0)
    (hneg : α ^ (-(k : ℤ)) = 2 - α) (e : ℤ → ℝ)
    (hrec : ∀ n : ℤ, 1 < n → e n = ∑ i ∈ Finset.range k, e (n - 1 - (i : ℤ)))
    (hbase : ∑ i ∈ Finset.range k, ddb_weight k α i * e (1 - (i : ℤ)) = 0) :
    ∀ n : ℤ, 1 ≤ n →
      ∑ i ∈ Finset.range k, ddb_weight k α i * e (n - (i : ℤ)) = 0 := by
  intro n hn
  refine Int.leInduction hbase ?_ n hn
  intro m hm ih
  rw [ddb_weighted_sum_step k α hαne hneg e hrec m hm, ih, mul_zero]

/-- From the first upper crossing, the error stays at least one half for a full window. -/
private theorem ddb_positive_chain (k : ℕ) (e : ℤ → ℝ)
    (hstep : ∀ n : ℤ, 2 ≤ n → e (n + 1) = 2 * e n - e (n - (k : ℤ)))
    (m : ℤ) (hm : 2 ≤ m) (hbad : (1 : ℝ) / 2 ≤ e m)
    (hprev : ∀ q : ℤ, 2 - (k : ℤ) ≤ q → q < m → e q < 1 / 2) :
    ∀ j : ℕ, j < k → (1 : ℝ) / 2 ≤ e (m + (j : ℤ)) := by
  intro j hj
  induction j with
  | zero => simpa using hbad
  | succ j ih =>
      have hcur := ih (by omega)
      have hq := hprev (m + (j : ℤ) - (k : ℤ)) (by omega) (by omega)
      rw [Nat.cast_succ, ← add_assoc, hstep _ (by omega)]
      linarith

/-- A first crossing of the upper threshold would make the weighted sum positive. -/
private theorem ddb_error_lt_half (k : ℕ) (hk : 2 ≤ k) (α : ℝ) (hα1 : 1 < α)
    (e : ℤ → ℝ)
    (hstep : ∀ n : ℤ, 2 ≤ n → e (n + 1) = 2 * e n - e (n - (k : ℤ)))
    (hinv : ∀ n : ℤ, 1 ≤ n →
      ∑ i ∈ Finset.range k, ddb_weight k α i * e (n - (i : ℤ)) = 0)
    (hinit : ∀ n : ℤ, 2 - (k : ℤ) ≤ n → n ≤ 1 → e n < 1 / 2) :
    ∀ n : ℤ, 2 - (k : ℤ) ≤ n → e n < 1 / 2 := by
  intro n
  refine Int.strongRec (m := 2) ?_ ?_ n
  · intro m hm hlo
    exact hinit m hlo (by omega)
  · intro m hm ih _
    by_contra! hbad
    have hchain := ddb_positive_chain k e hstep m hm hbad (fun q hlo hlt => ih q hlt hlo)
    apply (hinv (m + (k : ℤ) - 1) (by omega)).not_gt
    apply Finset.sum_pos
    · intro i hi
      have hik := Finset.mem_range.mp hi
      apply mul_pos (ddb_weight_pos k α hα1 i hik)
      rw [show m + (k : ℤ) - 1 - (i : ℤ) = m + ((k - 1 - i : ℕ) : ℤ) by omega]
      exact lt_of_lt_of_le (by norm_num) (hchain (k - 1 - i) (by omega))
    · exact ⟨0, Finset.mem_range.mpr (by omega)⟩

/-- A zero positive weighted functional prevents any error from reaching one half. -/
private theorem ddb_error_bound (k : ℕ) (hk : 2 ≤ k) (α : ℝ) (hα1 : 1 < α)
    (e : ℤ → ℝ)
    (hstep : ∀ n : ℤ, 2 ≤ n → e (n + 1) = 2 * e n - e (n - (k : ℤ)))
    (hinv : ∀ n : ℤ, 1 ≤ n →
      ∑ i ∈ Finset.range k, ddb_weight k α i * e (n - (i : ℤ)) = 0)
    (hinit : ∀ n : ℤ, 2 - (k : ℤ) ≤ n → n ≤ 1 → |e n| < 1 / 2) :
    ∀ n : ℤ, 2 - (k : ℤ) ≤ n → |e n| < 1 / 2 := by
  intro n hn
  rw [abs_lt]
  constructor
  · rw [neg_lt]
    apply ddb_error_lt_half k hk α hα1 (fun m => -e m) _ _ _ n hn
    · intro m hm
      rw [hstep m hm]
      ring
    · intro m hm
      simp only [mul_neg, Finset.sum_neg_distrib, hinv m hm, neg_zero]
    · intro m hlo hhi
      exact neg_lt.mp (abs_lt.mp (hinit m hlo hhi)).1
  · exact ddb_error_lt_half k hk α hα1 e hstep hinv
      (fun m hlo hhi => (abs_lt.mp (hinit m hlo hhi)).2) n hn

/-- The Binet term `c * α ^ (n - 1)` satisfies the same recurrence as `F`:
this is the exact-sequence step of Dresden–Du, following from `hαroot`
(`∑ i ∈ range k, α ^ (-(i + 1)) = 1` after clearing denominators). -/
private theorem binet_term_recurrence (k : ℕ) (α : ℝ) (hαpos : 0 < α)
    (hαroot : α ^ k = ∑ i ∈ Finset.range k, α ^ i) (c : ℝ) (n : ℤ) :
    c * α ^ (n - 1) = ∑ i ∈ Finset.range k, c * α ^ (n - 1 - (i : ℤ) - 1) := by
  have hαne : α ≠ 0 := ne_of_gt hαpos
  have hk : 1 ≤ k := by
    by_contra! h
    have : k = 0 := by omega
    simp [this] at hαroot
  have hexp (i : ℕ) : c * α ^ (n - 1 - (i : ℤ) - 1) =
      c * α ^ (n - 2) * α ^ (-(i : ℤ)) := by
    rw [show n - 1 - (i : ℤ) - 1 = n - 2 + -(i : ℤ) by ring, zpow_add₀ hαne, mul_assoc]
  rw [Finset.sum_congr rfl fun i _ => hexp i, ← Finset.mul_sum,
    ddb_sum_reciprocal_powers k hk α hαne hαroot, mul_assoc, ← zpow_add_one₀ hαne]
  rw [show n - 2 + 1 = n - 1 by ring]

/-- Subtracting the Binet term from `F` preserves the `k`-term recurrence. -/
private theorem ddb_error_recurrence (k : ℕ) (F : ℤ → ℤ)
    (hFrec : ∀ n : ℤ, 1 < n → F n = ∑ i ∈ Finset.range k, F (n - 1 - (i : ℤ)))
    (α : ℝ) (hαpos : 0 < α) (hαroot : α ^ k = ∑ i ∈ Finset.range k, α ^ i)
    (c : ℝ) (n : ℤ) (hn : 1 < n) :
    (F n : ℝ) - c * α ^ (n - 1) =
      ∑ i ∈ Finset.range k,
        (((F (n - 1 - (i : ℤ)) : ℤ) : ℝ) - c * α ^ (n - 1 - (i : ℤ) - 1)) := by
  have hFreal : (F n : ℝ) =
      ∑ i ∈ Finset.range k, ((F (n - 1 - (i : ℤ)) : ℤ) : ℝ) := by
    exact_mod_cast hFrec n hn
  rw [hFreal, binet_term_recurrence k α hαpos hαroot c n]
  exact (Finset.sum_sub_distrib ..).symm

/-- The initial error window `2-k, …, 1` lies strictly inside the rounding interval. -/
private theorem ddb_initial_error_bound (k : ℕ) (F : ℤ → ℤ)
    (hFzero : ∀ n : ℤ, 2 - (k : ℤ) ≤ n → n < 1 → F n = 0) (hFone : F 1 = 1)
    (α c : ℝ) (hα1 : 1 < α) (hcpos : 0 < c) (hchalf : (1 : ℝ) / 2 < c)
    (hcone : c < 1) (hcdiv : c / α < 1 / 2) :
    ∀ n : ℤ, 2 - (k : ℤ) ≤ n → n ≤ 1 → |(F n : ℝ) - c * α ^ (n - 1)| < 1 / 2 := by
  intro n hnlo hn1
  rcases lt_or_eq_of_le hn1 with hn | rfl
  · have hpowpos : 0 < α ^ (n - 1) := zpow_pos (by linarith) _
    have hpowle : α ^ (n - 1) ≤ α ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ hα1.le (by omega)
    have hmul := mul_le_mul_of_nonneg_left hpowle hcpos.le
    have hmul' : c * α ^ (n - 1) ≤ c / α := by
      simpa [zpow_neg_one, div_eq_mul_inv] using hmul
    rw [hFzero n hnlo hn]
    norm_num
    rw [abs_of_pos hcpos, abs_of_pos hpowpos]
    linarith
  · rw [hFone]
    norm_num
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- The Binet coefficient makes the weighted initial error functional vanish. -/
private theorem ddb_initial_weighted_sum (k : ℕ) (hk : 1 ≤ k) (F : ℤ → ℤ)
    (hFzero : ∀ n : ℤ, 2 - (k : ℤ) ≤ n → n < 1 → F n = 0) (hFone : F 1 = 1)
    (α c : ℝ)
    (hzero : ddb_weight k α 0 = α - 1)
    (hnorm : ∑ i ∈ Finset.range k, ddb_weight k α i * α ^ (-(i : ℤ)) =
      2 + ((k : ℝ) + 1) * (α - 2))
    (hcden : c * (2 + ((k : ℝ) + 1) * (α - 2)) = α - 1) :
    ∑ i ∈ Finset.range k, ddb_weight k α i *
      ((F (1 - (i : ℤ)) : ℝ) - c * α ^ (1 - (i : ℤ) - 1)) = 0 := by
  have hFsum : ∑ i ∈ Finset.range k,
      ddb_weight k α i * (F (1 - (i : ℤ)) : ℝ) = ddb_weight k α 0 := by
    have hsplit := Finset.sum_range_succ'
      (fun i => ddb_weight k α i * (F (1 - (i : ℤ)) : ℝ)) (k - 1)
    rw [show k - 1 + 1 = k by omega] at hsplit
    rw [hsplit]
    have hprefix : ∑ i ∈ Finset.range (k - 1),
        ddb_weight k α (i + 1) * (F (1 - ((i + 1 : ℕ) : ℤ)) : ℝ) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hFzero]
      · simp
      · have hi' := Finset.mem_range.mp hi
        push_cast
        omega
      · push_cast
        omega
    rw [hprefix, zero_add]
    norm_num [hFone]
  calc
    ∑ i ∈ Finset.range k, ddb_weight k α i *
        ((F (1 - (i : ℤ)) : ℝ) - c * α ^ (1 - (i : ℤ) - 1)) =
        (∑ i ∈ Finset.range k, ddb_weight k α i * (F (1 - (i : ℤ)) : ℝ)) -
          c * ∑ i ∈ Finset.range k, ddb_weight k α i * α ^ (-(i : ℤ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring_nf
    _ = 0 := by rw [hFsum, hzero, hnorm, hcden, sub_self]

/-- An integer within one half of a real number is its nearest-integer floor. -/
private theorem ddb_floor_of_abs_sub_lt (m : ℤ) (y : ℝ)
    (h : |(m : ℝ) - y| < 1 / 2) : m = ⌊y + 1 / 2⌋ := by
  symm
  rw [Int.floor_eq_iff]
  rw [abs_lt] at h
  constructor <;> linarith

/-! # Simplified Binet formula for k-generalized Fibonacci numbers -/

/-- **Simplified Binet formula for k-generalized Fibonacci numbers from an initial window.**
Let $k \ge 2$ and let $F : \mathbb{Z} \to \mathbb{Z}$ satisfy $F(n) = 0$ for all integers $n$ with
$2 - k \le n < 1$, $F(1) = 1$, and $F(n) = \sum_{i=0}^{k-1} F(n - 1 - i)$ for all integers
$n > 1$. Let $\alpha$ be a positive real number with $\alpha^k = \sum_{i=0}^{k-1} \alpha^i$, and
put $c = (\alpha - 1)/(2 + (k + 1)(\alpha - 2))$. Then for every integer $n \ge 2 - k$,
$F(n) = \lfloor c\,\alpha^{n-1} + 1/2 \rfloor$.

Proof: We follow Dresden–Du's recurrence and first-crossing route, replacing their appeal to
the non-dominant-root results of Miles (1960) and Miller (1971) with an exact positive weighted
invariant.

Source: G. P. B. Dresden and Z. Du, *A Simplified Binet Formula for k-Generalized
Fibonacci Numbers*, Journal of Integer Sequences 17 (2014), Article 14.4.7,
Theorem T2, lines 209-218,
<https://cs.uwaterloo.ca/journals/JIS/VOL17/Dresden/dresden6.tex>.
-/
public theorem dresden_du_simplified_binet_of_initial_window :
    ∀ (k : ℕ) (_hk : 2 ≤ k) (F : ℤ → ℤ)
      (_hFzero : ∀ n : ℤ, 2 - (k : ℤ) ≤ n → n < 1 → F n = 0)
      (_hFone : F 1 = 1)
      (_hFrec : ∀ n : ℤ, 1 < n → F n = ∑ i ∈ Finset.range k, F (n - 1 - (i : ℤ))) (α : ℝ)
      (_hαpos : 0 < α) (_hαroot : α ^ k = ∑ i ∈ Finset.range k, α ^ i),
      ∀ n : ℤ, 2 - (k : ℤ) ≤ n →
        F n = ⌊((α - 1) / (2 + ((k : ℝ) + 1) * (α - 2))) * α ^ (n - 1) + 1 / 2⌋ := by
  intro k hk F hFzero hFone hFrec α hαpos hαroot n hn
  have hα1 := alpha_gt_one k hk α hαpos hαroot
  have hkey := alpha_key_identity k α hα1 hαroot
  have hαlt := alpha_lt_two k α hαpos hkey
  have hpowgt := ddb_alpha_pow_gt k hk α hα1 hαroot
  have hden := denom_pos k hk α hα1 hkey hpowgt.le
  let c : ℝ := (α - 1) / (2 + ((k : ℝ) + 1) * (α - 2))
  let e : ℤ → ℝ := fun m => (F m : ℝ) - c * α ^ (m - 1)
  have hαne : α ≠ 0 := ne_of_gt hαpos
  have hcpos : 0 < c := c_pos k α hα1 hden
  have hpred := ddb_alpha_pow_pred_gt k hk α hα1 hαroot
  have hchalf : (1 : ℝ) / 2 < c := ddb_c_gt_half k hk α hαlt hden
  have hcone : c < 1 := ddb_c_lt_one k α hαlt hkey hpowgt hden
  have hcdiv : c / α < (1 : ℝ) / 2 :=
    ddb_c_div_alpha_lt_half k hk α hαpos hαlt hkey hpred hden
  have hneg := ddb_zpow_neg_k k α hαpos hkey
  have hweightzero := ddb_weight_zero k α hneg
  have hnorm := ddb_weight_normalization k (by omega) α hαne hneg hαroot
  have hcden : c * (2 + ((k : ℝ) + 1) * (α - 2)) = α - 1 := by
    exact div_mul_cancel₀ (α - 1) (ne_of_gt hden)
  have herec : ∀ m : ℤ, 1 < m →
      e m = ∑ i ∈ Finset.range k, e (m - 1 - (i : ℤ)) := by
    intro m hm
    simpa [e] using ddb_error_recurrence k F hFrec α hαpos hαroot c m hm
  have hstep : ∀ m : ℤ, 2 ≤ m → e (m + 1) = 2 * e m - e (m - (k : ℤ)) :=
    ddb_recurrence_step k e herec
  have hbase : ∑ i ∈ Finset.range k, ddb_weight k α i * e (1 - (i : ℤ)) = 0 := by
    simpa [e] using ddb_initial_weighted_sum k (by omega) F hFzero hFone α c hweightzero hnorm
      hcden
  have hinv : ∀ m : ℤ, 1 ≤ m →
      ∑ i ∈ Finset.range k, ddb_weight k α i * e (m - (i : ℤ)) = 0 :=
    ddb_weighted_sum_zero k α hαne hneg e herec hbase
  have hinit : ∀ m : ℤ, 2 - (k : ℤ) ≤ m → m ≤ 1 → |e m| < 1 / 2 := by
    intro m hmlo hmhi
    simpa [e] using ddb_initial_error_bound k F hFzero hFone α c hα1 hcpos hchalf hcone hcdiv
      m hmlo hmhi
  have herr : |e n| < (1 : ℝ) / 2 :=
    ddb_error_bound k hk α hα1 e hstep hinv hinit n hn
  apply ddb_floor_of_abs_sub_lt (F n) (c * α ^ (n - 1))
  simpa [e] using herr

/-- **Dresden–Du simplified Binet formula.** Let $k \ge 2$ and let $F : \mathbb{Z} \to \mathbb{Z}$
satisfy $F(n) = 0$ for all integers $n < 1$, $F(1) = 1$, and
$F(n) = \sum_{i=0}^{k-1} F(n - 1 - i)$ for all integers $n > 1$. Let $\alpha$ be a positive real
number with $\alpha^k = \sum_{i=0}^{k-1} \alpha^i$, and suppose that every positive real $\beta$
with $\beta^k = \sum_{i=0}^{k-1} \beta^i$ equals $\alpha$. Put
$c = (\alpha - 1)/(2 + (k + 1)(\alpha - 2))$. Then for every integer $n \ge 2 - k$,
$F(n) = \lfloor c\,\alpha^{n-1} + 1/2 \rfloor$.

Proves `Wanted` entry `dresden_du_simplified_binet`.

Source: G. P. B. Dresden and Z. Du, *A Simplified Binet Formula for k-Generalized
Fibonacci Numbers*, Journal of Integer Sequences 17 (2014), Article 14.4.7,
Theorem T2, lines 209-218,
<https://cs.uwaterloo.ca/journals/JIS/VOL17/Dresden/dresden6.tex>. -/
public theorem dresden_du_simplified_binet :
    ∀ (k : ℕ) (_hk : 2 ≤ k) (F : ℤ → ℤ) (_hFneg : ∀ n : ℤ, n < 1 → F n = 0)
      (_hFone : F 1 = 1)
      (_hFrec : ∀ n : ℤ, 1 < n → F n = ∑ i ∈ Finset.range k, F (n - 1 - (i : ℤ))) (α : ℝ)
      (_hαpos : 0 < α) (_hαroot : α ^ k = ∑ i ∈ Finset.range k, α ^ i)
      (_hαuniq : ∀ β : ℝ, 0 < β → β ^ k = ∑ i ∈ Finset.range k, β ^ i → β = α),
      ∀ n : ℤ, 2 - (k : ℤ) ≤ n →
        F n = ⌊((α - 1) / (2 + ((k : ℝ) + 1) * (α - 2))) * α ^ (n - 1) + 1 / 2⌋ := by
  intro k hk F hFneg hFone hFrec α hαpos hαroot _hαuniq
  exact dresden_du_simplified_binet_of_initial_window k hk F (fun n _ hn => hFneg n hn)
    hFone hFrec α hαpos hαroot

end MetaMathlibExt
end
