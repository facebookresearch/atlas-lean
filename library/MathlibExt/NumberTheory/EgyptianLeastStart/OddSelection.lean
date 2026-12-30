/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EgyptianLeastStart.SmallTargets
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Selecting the first part of the sum from odd denominators

For `t ≥ 10000`, four consecutive blocks of odd denominators each give at least a quarter. Stop
when the sum including the prescribed first term reaches `1 - 1/1000`. Each extra
term is small, so the remaining gap is in the target interval.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.EgyptianLeastStart

open Finset

/-- Apply `Finset.card_nsmul_le_sum` with lower bound `1/(4m)` on the block. -/
private lemma odd_block {m : ℕ} (hm : 0 < m) :
    1 / 4 ≤ ∑ i ∈ Ioc m (2 * m), (1 : ℚ) / ↑(2 * i - 1 : ℕ) := by
  calc
    _ = #(Ioc m (2 * m)) • ((1 : ℚ) / (4 * m)) := by
      rw [Nat.card_Ioc, show 2 * m - m = m by omega, nsmul_eq_mul]
      have hm' : (0 : ℚ) < m := by exact_mod_cast hm
      field_simp
    _ ≤ _ := by
      refine card_nsmul_le_sum _ _ _ (fun i hi => ?_)
      obtain ⟨hl, hh⟩ := mem_Ioc.mp hi
      apply one_div_le_one_div_of_le
      · exact_mod_cast (show 0 < 2 * i - 1 by omega)
      · exact_mod_cast (show 2 * i - 1 ≤ 4 * m by omega)

private lemma odd_interval {t : ℕ} (ht : 0 < t) :
    ∃ s : Finset ℕ, (∀ n ∈ s, 4 * t < n ∧ n ≤ 100 * t ∧ Odd n) ∧
      1 ≤ ∑ n ∈ s, (1 : ℚ) / n := by
  let f (i : ℕ) := 2 * i - 1
  let g (i : ℕ) := (1 : ℚ) / f i
  have hi : Set.InjOn f ↑(Ioc (2 * t) (32 * t)) := by
    intro x hx y hy h
    unfold f at h
    omega
  refine ⟨(Ioc (2 * t) (32 * t)).image f, ?_, ?_⟩
  · intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    obtain ⟨hl, hh⟩ := mem_Ioc.mp hi
    unfold f
    exact ⟨by omega, by omega, Nat.odd_iff.mpr (by omega)⟩
  · rw [sum_image hi]
    have h (m : ℕ) (hm : 0 < m) : 1 / 4 ≤ ∑ i ∈ Ioc (m * t) (2 * m * t), g i := by
      rw [mul_assoc]
      exact odd_block (Nat.mul_pos hm ht)
    change 1 ≤ ∑ i ∈ Ioc (2 * t) (32 * t), g i
    rw [← sum_Ioc_consecutive g (show 2 * t ≤ 16 * t by omega) (by omega),
      ← sum_Ioc_consecutive g (show 2 * t ≤ 8 * t by omega) (by omega),
      ← sum_Ioc_consecutive g (show 2 * t ≤ 4 * t by omega) (by omega)]
    have h₂ := h 2 (by decide)
    have h₄ := h 4 (by decide)
    have h₈ := h 8 (by decide)
    have h₁₆ := h 16 (by decide)
    norm_num at h₂ h₄ h₈ h₁₆
    linarith only [h₂, h₄, h₈, h₁₆]

private lemma select_until {s : Finset ℕ} {x : ℚ} (hx : 0 < x)
    (hs : ∀ n ∈ s, (1 : ℚ) / n ≤ 1 / 2000)
    (h : x ≤ ∑ n ∈ s, (1 : ℚ) / n) :
    ∃ a ⊆ s, x ≤ ∑ n ∈ a, (1 : ℚ) / n ∧ (∑ n ∈ a, (1 : ℚ) / n) ≤ x + 1 / 2000 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty] at h
    exact (hx.not_ge h).elim
  | @insert n s hn ih =>
    rcases le_or_gt x (∑ i ∈ s, (1 : ℚ) / i) with h' | h'
    · obtain ⟨a, ha, he⟩ := ih (fun i hi => hs i (mem_insert_of_mem hi)) h'
      exact ⟨a, ha.trans (subset_insert _ _), he⟩
    · refine ⟨_, Subset.rfl, h, ?_⟩
      rw [sum_insert hn, add_comm]
      exact add_le_add h'.le (hs n (mem_insert_self _ _))

/-- For `t ≥ 10000`, one can take `t` and a selection of odd denominators in
`(4t,100t]` so that the gap from one lies in `[1/2000,1/1000]`. -/
theorem odd_selection {t : ℕ} (ht : 10000 ≤ t) :
    ∃ a : Finset ℕ, t ∈ a ∧ (∀ n ∈ a, n = t ∨ (4 * t < n ∧ n ≤ 100 * t ∧ Odd n)) ∧
      1 / 2000 ≤ 1 - ∑ n ∈ a, (1 : ℚ) / n ∧ 1 - ∑ n ∈ a, (1 : ℚ) / n ≤ 1 / 1000 := by
  obtain ⟨s, hs, hsum⟩ := odd_interval (show 0 < t by omega)
  have ht' : (10000 : ℚ) ≤ t := by exact_mod_cast ht
  have hbound := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 10000) ht'
  have hsmall (n : ℕ) (hn : n ∈ s) : (1 : ℚ) / n ≤ 1 / 2000 := by
    have := (hs n hn).1
    exact one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 2000 ≤ n by omega))
  have hx : 0 < 1 - 1 / 1000 - (1 : ℚ) / t := by linarith only [hbound]
  obtain ⟨a, ha, hl, hh⟩ := select_until hx hsmall (by
    linarith only [hsum, show (0 : ℚ) ≤ 1 / t by positivity])
  have hnot : t ∉ a := fun ht' => by have := (hs t (ha ht')).1; omega
  refine ⟨insert t a, mem_insert_self _ _, ?_, ?_⟩
  · intro n hn
    exact (mem_insert.mp hn).imp_right fun h => hs n (ha h)
  · rw [sum_insert hnot]
    constructor <;> linarith only [hl, hh]

end MathlibExt.NumberTheory.EgyptianLeastStart
