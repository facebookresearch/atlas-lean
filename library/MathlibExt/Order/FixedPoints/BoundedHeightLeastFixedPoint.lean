/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Fin.Basic

/-!
# Least fixed points in orders of bounded height

Let `D` be a partial order with a least element in which every monotone sequence of length `b + 1`
repeats a value. Then every monotone `f : D → D` has a least fixed point, namely `f^[i] ⊥` for some
`i ≤ b`: the Kleene chain `⊥ ≤ f ⊥ ≤ f² ⊥ ≤ ⋯` stabilizes, and its limit lies below every fixed
point.
-/

@[expose] public section

namespace Monotone

/-- In a partial order with `⊥` where every monotone chain of length `b + 1` repeats, a monotone
map has a least fixed point. -/
theorem exists_isLeast_fixedPoint_of_chain_length {D : Type*} [PartialOrder D] [OrderBot D] {b : ℕ}
    (hb : ∀ (c : Fin (b + 1) → D), Monotone c → ∃ i j : Fin (b + 1), i < j ∧ c i = c j)
    (f : D → D) (hf : Monotone f) :
    ∃ x : D, f x = x ∧ ∀ y, f y = y → x ≤ y := by
  have iter_succ_le : ∀ n : ℕ, f^[n] ⊥ ≤ f^[n + 1] ⊥ := by
    intro n
    have h_bot : (⊥ : D) ≤ f ⊥ := bot_le
    change f^[n] ⊥ ≤ f^[n + 1] ⊥
    rw [Function.iterate_succ_apply]
    exact Monotone.iterate hf n h_bot
  have iter_le : ∀ m n : ℕ, m ≤ n → f^[m] ⊥ ≤ f^[n] ⊥ := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction k with
    | zero => simp
    | succ k ih =>
      exact (ih (Nat.le_add_right m k)).trans (iter_succ_le (m + k))
  have c_mono : Monotone (fun i : Fin (b + 1) => f^[↑i] ⊥) := by
    intro i j hij
    exact iter_le i.val j.val hij
  obtain ⟨i, j, hij, heq⟩ := hb _ c_mono
  have hij' : (i : ℕ) + 1 ≤ (j : ℕ) := by omega
  have h_eq_succ : f^[(i : ℕ)] ⊥ = f^[(i : ℕ) + 1] ⊥ :=
    le_antisymm (iter_succ_le i) (heq ▸ iter_le (↑i + 1) ↑j hij')
  have fixed : f (f^[(i : ℕ)] ⊥) = f^[(i : ℕ)] ⊥ := by
    have h_iter : f^[(i : ℕ) + 1] ⊥ = f (f^[(i : ℕ)] ⊥) := by
      rw [Function.iterate_succ_apply']
    rw [← h_iter, ← h_eq_succ]
  refine ⟨f^[(i : ℕ)] ⊥, fixed, fun y hy => ?_⟩
  suffices h : ∀ k : ℕ, f^[k] ⊥ ≤ y from h i
  intro k
  induction k with
  | zero => exact bot_le
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (hf ih).trans (le_of_eq hy)

end Monotone
