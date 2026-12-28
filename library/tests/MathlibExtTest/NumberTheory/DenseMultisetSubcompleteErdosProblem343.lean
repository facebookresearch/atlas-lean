/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DenseMultisetSubcompleteErdosProblem343
import MathlibExt.NumberTheory.ErdosProblem343.Compression
import MathlibExt.NumberTheory.ErdosProblem343.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for progressions in multiset sums

Test constant multiplicity and even-only support, the smallest finite radius, and extending
an even progression using odd terms that cannot be adjoined individually.
-/

open Filter MathlibExt.NumberTheory.MultisetProgression
open MathlibExt.NumberTheory.DenseMultisetSubcompleteErdosProblem343Wanted

example : ∃ M : ℕ, 0 < M ∧ ∃ a d : ℕ, 0 < d ∧
    ∀ i : ℕ, a + i * d ∈ multisetSubsetSums (fun _ ↦ M) := by
  obtain ⟨C, hC, h⟩ := denseMultisetSubcomplete_holds
  refine ⟨⌈C⌉₊, Nat.ceil_pos.mpr hC, h _ ?_⟩
  filter_upwards with N
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil C) (Nat.cast_nonneg N)

private def evenCopies (n : ℕ) := if 2 ∣ n then n * n else 0

private lemma even_sum {s : ℕ} (h : s ∈ multisetSubsetSums evenCopies) : 2 ∣ s := by
  obtain ⟨T, j, hj, rfl⟩ := h
  apply Finset.dvd_sum
  intro x hx
  by_cases he : 2 ∣ x
  · exact dvd_mul_of_dvd_right he _
  · have hz := (hj x hx).2
    simp [evenCopies, he] at hz
    simp [hz]

example (i : ℕ) : 2 + i * 2 ∈ multisetSubsetSums evenCopies := by
  let x := 2 + i * 2
  have he : 2 ∣ x := ⟨i + 1, by dsimp [x]; omega⟩
  have hx : 0 < x := by dsimp [x]; omega
  refine ⟨{x}, fun _ ↦ 1, ?_, by simp [x]⟩
  intro y hy
  obtain rfl := Finset.mem_singleton.mp hy
  refine ⟨hx, ?_⟩
  simp only [evenCopies, he, ↓reduceIte]
  exact Nat.succ_le_of_lt (Nat.mul_pos hx hx)

example : ∃ a d : ℕ, 0 < d ∧ 2 ∣ d ∧ ∀ i : ℕ, a + i * d ∈ multisetSubsetSums evenCopies := by
  obtain ⟨C, _, h⟩ := denseMultisetSubcomplete_holds
  obtain ⟨a, d, hd, hall⟩ := h evenCopies (by
    filter_upwards [eventually_ge_atTop (2 * ⌈C⌉₊ + 4)] with N hN
    let e := 2 * (N / 2)
    have he : e ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr (by dsimp [e]; omega)
    have hval : evenCopies e = e * e := by simp [evenCopies, e]
    calc C * N ≤ (⌈C⌉₊ : ℝ) * N := mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
         _ ≤ (evenCopies e : ℝ) := by
           rw [hval]
           exact_mod_cast (calc
             ⌈C⌉₊ * N ≤ ⌈C⌉₊ * (2 * e) := Nat.mul_le_mul_left _ (by dsimp [e]; omega)
             _ = (2 * ⌈C⌉₊) * e := by ring
             _ ≤ e * e := Nat.mul_le_mul_right _ (by dsimp [e]; omega))
         _ ≤ _ := Finset.single_le_sum (fun x _ ↦ Nat.cast_nonneg (evenCopies x)) he)
  have h₀ : 2 ∣ a := by simpa using even_sum (hall 0)
  have h₁ : 2 ∣ a + d := by simpa using even_sum (hall 1)
  exact ⟨a, d, hd, by omega, hall⟩

example : ∃ a, Covers (Multiset.replicate 8192 1) a 1 10 := by
  obtain ⟨a, d, hd, hd₁, h⟩ := long_progression 1 (by decide) (Multiset.replicate 8192 1)
    (fun x hx ↦ by have he := Multiset.eq_of_mem_replicate hx; omega)
    (by rw [Multiset.card_replicate, Nat.mul_one])
  have he : d = 1 := by omega
  subst d
  exact ⟨a, h⟩

example : ∃ (D : Multiset ℕ) (b : ℕ), 4 ≤ D.card ∧ (∀ x ∈ D, x = 1 ∨ x = 2) ∧
    ∀ t ≤ D, ∃ u ≤ (Finset.Icc 1 16).val, u.sum = b + t.sum := by
  let S := Finset.Icc 1 16
  obtain ⟨D, b, hD, hsize, h⟩ := compress S.val (r := 2) (H := 1) (by decide)
    (fun x hx ↦ Finset.mem_Icc.mp (show x ∈ Finset.Icc 1 16 from hx))
    (fun x ↦ Multiset.nodup_iff_count_le_one.mp S.nodup x)
  have hc : S.val.card = 16 := by change S.card = 16; simp [S]
  exact ⟨D, b, by omega, fun x hx ↦ by obtain ⟨h₁, h₂⟩ := hD x hx; omega, h⟩

example : ∃ t ≤ Multiset.replicate 8 2 + Multiset.replicate 8 3, t.sum = (24 : ℕ) := by
  have seed : Covers (Multiset.replicate 8 2) 0 2 8 := by
    intro i hi
    exact ⟨Multiset.replicate i 2, (Multiset.replicate_le_replicate _).mpr hi, by simp⟩
  obtain ⟨L, _, hgain, h⟩ := extend seed (by decide) (Multiset.replicate 8 3)
    (fun x hx ↦ by have he := Multiset.eq_of_mem_replicate hx; omega)
  simp only [Multiset.card_replicate] at hgain
  exact h 12 (by omega)
