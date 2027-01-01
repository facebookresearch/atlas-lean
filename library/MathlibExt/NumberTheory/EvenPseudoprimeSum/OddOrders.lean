/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EvenPseudoprimeSum.Trade
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Summing the allowances over odd orders

Count the odd numbers through 768. For larger odd numbers the
difference of successive reciprocal square roots with step two
dominates the reciprocal three-halves power.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Real Finset

private theorem step (x : ℝ) (hx : 2 < x) :
    1 / (x * √x) ≤ 1 / √(x - 2) - 1 / √x := by
  have h : 0 < x := by linarith
  have h' : 0 < x - 2 := by linarith
  have hle : (x + 1) * √(x - 2) ≤ x * √x := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
      sq_sqrt h'.le, sq_sqrt h.le]
    nlinarith
  field_simp
  linarith only [hle]

private theorem odd_tail (s : Finset ℕ) (ho : ∀ l ∈ s, Odd l) :
    ∀ n : ℕ, 2 < n → (∀ l ∈ s, n ≤ l) →
      (∑ l ∈ s, 1 / ((l : ℝ) * √l)) ≤ 1 / √((n : ℝ) - 2) := by
  induction s using Finset.induction_on_min with
  | empty =>
    intro n hn _
    rw [sum_empty]
    positivity
  | @insert l s hm ih =>
    intro n hn hl
    have h := hl l (mem_insert_self _ _)
    have hn' : (2 : ℝ) < n := by exact_mod_cast hn
    have h' : (n : ℝ) ≤ l := by exact_mod_cast h
    have hd (m) (h : m ∈ s) : l + 2 ≤ m := by
      have := hm m h
      have := Nat.odd_iff.mp (ho m (mem_insert_of_mem h))
      have := Nat.odd_iff.mp (ho l (mem_insert_self _ _))
      omega
    have hr := ih (fun m h => ho m (mem_insert_of_mem h)) (l + 2) (by omega) hd
    rw [Nat.cast_add, Nat.cast_ofNat, add_sub_cancel_right] at hr
    rw [sum_insert (show l ∉ s from fun h => lt_irrefl l (hm l h))]
    refine le_trans (b := 1 / √((l : ℝ) - 2)) ?_ ?_
    · linarith only [step l (hn'.trans_le h'), hr]
    apply one_div_le_one_div_of_le (sqrt_pos.mpr (by linarith))
    exact sqrt_le_sqrt (by linarith)

private theorem small_orders (s : Finset ℕ) (hs : ∀ l ∈ s, Odd l ∧ l ≤ 768) :
    s.card ≤ 384 := by
  have h (l) (hl : l ∈ s) := Nat.odd_iff.mp (hs l hl).1
  rw [← card_range 384]
  apply card_le_card_of_injOn (fun l => l / 2)
  · intro l hl
    exact mem_range.mpr (show l / 2 < 384 by have := (hs l hl).2; have := h l hl; omega)
  intro l hl m hm he
  change l / 2 = m / 2 at he
  have := h l hl
  have := h m hm
  omega

private theorem constant_bound : (1536 * √1536 / 4) * (1 / √767) ≤ 550 := by
  rw [mul_one_div, div_le_iff₀ (by positivity), div_le_iff₀ (by norm_num),
    ← sq_le_sq₀ (by positivity) (by positivity)]
  norm_num [mul_pow, Real.sq_sqrt]

/-- On any finite set of odd natural numbers the sum of each order
times its allowance is at most `384 + 550`. -/
theorem odd_bound (s : Finset ℕ) (ho : ∀ l ∈ s, Odd l) :
    (∑ l ∈ s, (l : ℝ) * errorTerm l) ≤ 384 + 550 := by
  rw [← sum_filter_add_sum_filter_not s (fun l => l ≤ 768)]
  apply add_le_add
  · let t := s.filter fun l => l ≤ 768
    have hc := small_orders t fun l h => ⟨ho l (mem_filter.mp h).1, (mem_filter.mp h).2⟩
    calc
      _ = ∑ _l ∈ t, (1 : ℝ) := by
        apply sum_congr rfl
        intro l h
        have hpos := (ho l (mem_filter.mp h).1).pos
        rw [errorTerm, ite_eq_left (mem_filter.mp h).2]
        field_simp
      _ ≤ _ := by simpa using (show (t.card : ℝ) ≤ 384 by exact_mod_cast hc)
  · let t := s.filter fun l => ¬l ≤ 768
    have hh := odd_tail t (fun l h => ho l (mem_filter.mp h).1) 769 (by decide)
      (fun l h => by have := (mem_filter.mp h).2; omega)
    rw [show (↑(769 : ℕ) : ℝ) - 2 = 767 by norm_num] at hh
    calc
      _ = (1536 * √1536 / 4) * (∑ l ∈ t, 1 / ((l : ℝ) * √l)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro l h
        have hpos := (ho l (mem_filter.mp h).1).pos
        rw [errorTerm, ite_eq_right (mem_filter.mp h).2]
        field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left hh (by positivity)).trans constant_bound

end MathlibExt.NumberTheory.EvenPseudoprimeSum
