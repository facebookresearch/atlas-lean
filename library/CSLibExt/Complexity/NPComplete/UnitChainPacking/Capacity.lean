/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitChainPacking.Slots
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Saturation of equal-capacity slots

The saving of a job in slot `t` over completing at time `T+1` is at most `T-t`.
Missing an early place loses a strictly positive saving.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

open Finset

/-- Total completion time when each slot below `T` contains `m` jobs. -/
def fullCost (m T : ℕ) := m * ∑ t ∈ range T, (t + 1)

variable {α : Type*} [Fintype α] {m T : ℕ} {u : α → ℕ}

/-- Counting the jobs of each early slot with a slot-dependent value `f` counts exactly
the jobs scheduled before `T`, with that value. -/
theorem count_slots (u : α → ℕ) (T : ℕ) (f : ℕ → ℕ) :
    (∑ t ∈ range T, (univ.filter fun j => u j = t).card * f t) =
      ∑ j, if u j < T then f (u j) else 0 := by
  have h := sum_fiberwise_eq_sum_filter' univ (range T) u f
  simp only [sum_const, smul_eq_mul] at h
  rw [h, sum_filter]
  simp only [mem_range]

/-- For exactly `m*T` jobs with capacity `m`, an unweighted sum at most `fullCost m T`
forces every slot below `T` to be full, all jobs to be early, and equality of costs. -/
theorem Fits.saturated (h : Fits m u) (hn : Fintype.card α = m * T)
    (hc : ∑ j, (u j + 1) ≤ fullCost m T) :
    (∀ t < T, (univ.filter fun j => u j = t).card = m) ∧
      (∀ j, u j < T) ∧ ∑ j, (u j + 1) = fullCost m T := by
  let a t := (univ.filter fun j => u j = t).card
  have htotal : fullCost m T + (∑ t ∈ range T, m * (T - t)) = m * T * (T + 1) := by
    unfold fullCost
    rw [mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ _t ∈ range T, m * (T + 1) := by
        apply sum_congr rfl
        intro t ht
        rw [← mul_add, show t + 1 + (T - t) = T + 1 by have := mem_range.mp ht; omega]
      _ = _ := by simp [mul_assoc, mul_left_comm]
  have hsave : m * T * (T + 1) ≤ (∑ j, (u j + 1)) + ∑ t ∈ range T, a t * (T - t) := by
    unfold a
    rw [count_slots u T (fun t => T - t), ← sum_add_distrib]
    have hl := sum_le_sum (s := univ) (fun (j : α) _ =>
      show T + 1 ≤ (u j + 1) + (if u j < T then T - u j else 0) by split <;> omega)
    simpa [hn] using hl
  have hle : ∀ t ∈ range T, a t * (T - t) ≤ m * (T - t) :=
    fun t _ => Nat.mul_le_mul_right _ (h t)
  have he := sum_le_sum hle
  have heq : ∀ t < T, a t = m := by
    intro t ht
    by_contra hne
    have lt := sum_lt_sum hle ⟨t, mem_range.mpr ht,
      Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne (h t) hne) (by omega)⟩
    omega
  refine ⟨heq, ?_, by omega⟩
  intro j
  by_contra hnlt
  have hall : (∑ j, if u j < T then 1 else 0) = m * T := by
    rw [← count_slots u T (fun _ => 1)]
    calc
      _ = ∑ _t ∈ range T, m := sum_congr rfl fun t ht => by
        rw [mul_one]; exact heq t (mem_range.mp ht)
      _ = _ := by simp [mul_comm]
  have hs := sum_lt_sum (s := univ) (fun k _ =>
    show (if u k < T then 1 else 0) ≤ 1 by split <;> omega)
    ⟨j, mem_univ _, by simp [hnlt]⟩
  simp [hall, hn] at hs

end MetaMathlibExt.Complexity.NPComplete.UnitChainPacking
