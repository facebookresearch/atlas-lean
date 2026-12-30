/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SplitThueRecurrenceSplitThueRecurrenceRootsAsymptotic

/-!
# Tests for the asymptotics of the roots of a split Thue family

The example family with `d = 3`, `G 1 n = 3 ^ n`, `G 2 n = 5 ^ n + 1` and `G 3 n = 5 ^ n + 2 ^ n`
exercises every part of `MetaMathlibExt.splitThue_recurrence_roots_asymptotic`: real roots,
existence of an admissible labelling, and the error term in both branches of its rate
(`Γ 1 = 25` and `Γ 2 = Γ 3 = 10`).
-/

namespace MathlibExtTest.NumberTheory.SplitThueRecurrenceSplitThueRecurrenceRootsAsymptotic

open MetaMathlibExt

private def exG : ℕ → ℕ → ℤ :=
  fun i n => if i = 1 then 3 ^ n else if i = 2 then 5 ^ n + 1 else 5 ^ n + 2 ^ n

private def exγ : ℕ → ℝ := fun i => if i = 1 then 3 else 5

private def exδ : ℕ → ℂ := fun i => if i = 2 then 1 else 2

private theorem exFam : IsSplitThueRecurrenceFamily 3 exG exγ exδ := by
  unfold exG exγ exδ
  refine ⟨le_rfl, fun i => if i = 1 then {3} else if i = 2 then {5, 1} else {5, 2},
    fun _ _ => 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have : i = 1 ∨ i = 2 ∨ i = 3 := by simp only [Finset.mem_Icc] at hi; omega
    rcases this with rfl | rfl | rfl <;> refine ⟨fun _ _ => one_ne_zero, fun n => ?_⟩ <;>
      norm_num [Finset.sum_pair]
  · intro i hi
    have : i = 1 ∨ i = 2 ∨ i = 3 := by simp only [Finset.mem_Icc] at hi; omega
    rcases this with rfl | rfl | rfl <;> norm_num
  · norm_num
  · intro a ha b hb hab
    simp only [Set.mem_Icc] at ha hb
    obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 2 := by omega
    norm_num
  · norm_num
  · norm_num
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem exγ1 : 0 < exγ 1 := by norm_num [exγ]

private theorem icc_one_three : Finset.Icc 1 3 = {1, 2, 3} := by decide

-- Eventually every complex root of `(z - G 1 n) (z - G 2 n) (z - G 3 n) = 1` is real.
example : ∃ N : ℕ, ∀ n ≥ N, ∀ z : ℂ,
    (z - exG 1 n) * (z - exG 2 n) * (z - exG 3 n) = 1 → z.im = 0 := by
  obtain ⟨N, hN⟩ := (splitThue_recurrence_roots_asymptotic exFam exγ1).1
  refine ⟨N, fun n hn z hz => hN n hn z ?_⟩
  rw [icc_one_three, Finset.prod_insert (by decide), Finset.prod_pair (by decide), ← mul_assoc]
  exact hz

-- An admissible labelling exists; here its roots close to `G 2 n` and `G 3 n`.
example : ∃ α : ℕ → ℕ → ℝ, ∃ N : ℕ, ∀ n ≥ N,
    (α n 2 - exG 1 n) * (α n 2 - exG 2 n) * (α n 2 - exG 3 n) = 1 ∧
      |α n 2 - exG 2 n| < 1 / 2 ∧
    (α n 3 - exG 1 n) * (α n 3 - exG 2 n) * (α n 3 - exG 3 n) = 1 ∧
      |α n 3 - exG 3 n| < 1 / 2 := by
  obtain ⟨α, N, hN⟩ := (splitThue_recurrence_roots_asymptotic exFam exγ1).2.1
  refine ⟨α, N, fun n hn => ?_⟩
  obtain ⟨h2, h2'⟩ := hN n hn 2 (by decide)
  obtain ⟨h3, h3'⟩ := hN n hn 3 (by decide)
  rw [icc_one_three, Finset.prod_insert (by decide), Finset.prod_pair (by decide),
    ← mul_assoc] at h2 h3
  exact ⟨h2, h2', h3, h3'⟩

-- The error term at `i = 1` (the branch `i ≤ d - 2`), with rate `Γ 1 = 5 ^ 2 = 25`.
example (α : ℕ → ℕ → ℝ)
    (hα : ∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ Finset.Icc 1 3,
      ∏ k ∈ Finset.Icc 1 3, (α n i - exG k n) = 1 ∧ |α n i - exG i n| < 1 / 2) :
    ∃ (C : ℝ) (N : ℕ), ∀ n ≥ N,
      |(α n 1 - exG 1 n) * (((exG 1 n : ℝ) - exG 2 n) * ((exG 1 n : ℝ) - exG 3 n)) - 1| ≤
        C * (1 / 25 : ℝ) ^ n := by
  obtain ⟨C, N, hN⟩ := (splitThue_recurrence_roots_asymptotic exFam exγ1).2.2 α hα 1
    (by decide)
  refine ⟨C, N, fun n hn => ?_⟩
  have h := hN n hn
  have he : (Finset.Icc 1 3).erase 1 = {2, 3} := by decide
  have hI : Finset.Icc (1 + 1) (3 - 2) = (∅ : Finset ℕ) := by decide
  rw [he, Finset.prod_pair (by decide), hI] at h
  norm_num [exγ] at h
  exact h

-- The error term at `i = 2` (the critical pair), with rate `Γ 2 = 5 * ‖δ 3‖ = 10`.
example (α : ℕ → ℕ → ℝ)
    (hα : ∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ Finset.Icc 1 3,
      ∏ k ∈ Finset.Icc 1 3, (α n i - exG k n) = 1 ∧ |α n i - exG i n| < 1 / 2) :
    ∃ (C : ℝ) (N : ℕ), ∀ n ≥ N,
      |(α n 2 - exG 2 n) * (((exG 2 n : ℝ) - exG 1 n) * ((exG 2 n : ℝ) - exG 3 n)) - 1| ≤
        C * (1 / 10 : ℝ) ^ n := by
  obtain ⟨C, N, hN⟩ := (splitThue_recurrence_roots_asymptotic exFam exγ1).2.2 α hα 2
    (by decide)
  refine ⟨C, N, fun n hn => ?_⟩
  have h := hN n hn
  have he : (Finset.Icc 1 3).erase 2 = {1, 3} := by decide
  have hn2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [he, Finset.prod_pair (by decide)] at h
  norm_num [exγ, exδ, hn2] at h
  exact h

end MathlibExtTest.NumberTheory.SplitThueRecurrenceSplitThueRecurrenceRootsAsymptotic
