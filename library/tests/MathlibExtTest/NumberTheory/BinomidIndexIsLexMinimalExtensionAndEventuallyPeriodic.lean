/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BinomidIndexIsLexMinimalExtensionAndEventuallyPeriodic
import Mathlib.Data.Rat.Cast.Order
import MathlibExt.NumberTheory.BinomidPartialSum
import MathlibExt.NumberTheory.BinomidIndexBinomidUpperAverageEqISup

/-!
# Tests for the Average Condition and eventual periodicity

The binomid index `(0, 3, 1, 2, 1, 2, …)` satisfies the Average Condition and has a
nonconstant periodic tail. The theorem gives a positive even eventual period and a
prefix determining its lex-minimal extension uniquely; no period works from the start.

Source: Caalim and Tanaka, *Lexicographically Minimal Extension of a Finite
Binomid Index*, INTEGERS 24 (2024), Article A53, Theorem 1
(`integers-2024-A53-thm-1`).
-/

namespace MathlibExtTest.NumberTheory.BinomidIndexIsLexMinimalExtensionAndEventuallyPeriodic

open MetaMathlibExt

private def sequence (i : ℕ) : ℕ :=
  if i = 0 then 0 else if i = 1 then 3 else if i % 2 = 0 then 1 else 2

private theorem sum_sequence (n : ℕ) :
    ∑ i ∈ Finset.range n, sequence i =
      3 * (n / 2) + if 3 ≤ n ∧ n % 2 = 1 then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold sequence
    split_ifs <;> omega

private theorem sequence_binomid : IsBinomidIndex sequence := by
  apply (isBinomidIndex_iff_partialSum sequence).1.mpr
  intro k n _ hkn
  simp only [sum_sequence]
  split_ifs <;> omega

private theorem sequence_averageCondition : BinomidAverageCondition sequence := by
  refine ⟨2, by decide, ?_⟩
  rw [sequence_binomid.binomidUpperAverage_eq_iSup]
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun hn => ?_
    apply EReal.coe_le_coe_iff.mpr
    apply Rat.cast_le.mpr
    apply (binomidAverage_le_iff (by omega) (by decide : 0 < 2)).mpr
    simp only [sum_sequence]
    split_ifs <;> omega
  · exact le_iSup_of_le 2 (le_iSup_of_le (by decide : 1 ≤ 2) le_rfl)

example : IsLexMinimalExtension sequence ∧
    ∃ N p : ℕ, 2 ≤ p ∧ 2 ∣ p ∧ ∀ n, N ≤ n → sequence (n + p) = sequence n := by
  obtain ⟨hlex, N, p, hp, hperiod⟩ :=
    sequence_binomid.isLexMinimalExtension_and_eventually_periodic sequence_averageCondition
  have h := hperiod (2 * (N + 2)) (by omega)
  have hmod : p % 2 = 0 := by
    simp only [sequence] at h
    split_ifs at h <;> omega
  exact ⟨hlex, N, p, by omega, Nat.dvd_iff_mod_eq_zero.mpr hmod, hperiod⟩

example : ¬ ∃ p : ℕ, 0 < p ∧ ∀ n, sequence (n + p) = sequence n := by
  rintro ⟨p, hp, hperiod⟩
  have h := hperiod 0
  simp only [sequence] at h
  split_ifs at h; omega

example : ∃ m : ℕ, IsLexMinimalExtensionOf sequence m ∧
    ∀ γ : ℕ → ℕ, IsLexMinimalExtensionOf γ m →
      (∀ i < m, γ i = sequence i) → γ = sequence := by
  obtain ⟨⟨m, hm⟩, _⟩ :=
    sequence_binomid.isLexMinimalExtension_and_eventually_periodic sequence_averageCondition
  exact ⟨m, hm, fun γ hγ hprefix => hγ.eq_of_prefix_eq hm hprefix⟩

end MathlibExtTest.NumberTheory.BinomidIndexIsLexMinimalExtensionAndEventuallyPeriodic
