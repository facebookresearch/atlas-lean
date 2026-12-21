/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumTwoPower
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! # Tests for the square-weighted zero-sum obstructions for even squares -/

open MetaMathlibExt

-- Modulo four the only nonzero square is one, so any nonempty support sums to its size.
example : ¬ HasWeightedZeroSumSubseq (squareSet 4) (fun _ : Fin 3 => 1) := by
  intro h
  obtain ⟨J, hJ, w, hw, hsum⟩ := hasWeightedZeroSumSubseq_iff.mp h
  have hcount : (∑ i ∈ J, w i * 1) = (J.card : ZMod 4) := by
    calc
      _ = ∑ _ ∈ J, (1 : ZMod 4) := by
        apply Finset.sum_congr rfl
        intro i hi
        obtain ⟨hne, y, hy⟩ := mem_squareSet_iff.mp (hw i hi)
        rw [mul_one, hy]
        exact (by decide : ∀ y : ZMod 4, y ^ 2 ≠ 0 → y ^ 2 = 1) y (hy ▸ hne)
      _ = _ := by simp
  have hcard : J.card ≤ 3 := by simpa using J.card_le_univ
  have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp (hcount.symm.trans hsum)
  exact (by omega : ¬ 4 ≤ J.card) (Nat.le_of_dvd (Finset.card_pos.mpr hJ) hdvd)

-- Distinct lifts of one modulo four, where nonunit square weights are also possible.
example : ¬ HasWeightedZeroSumSubseq (squareSet 16) (![1, 5, 13] : Fin 3 → ZMod 16) := by
  apply no_squareWeightedSubseq_three_units_twoPower 4 (by decide) (by decide)
  · intro i
    fin_cases i
    · exact (ZMod.isUnit_iff_coprime 1 16).mpr (by decide)
    · exact (ZMod.isUnit_iff_coprime 5 16).mpr (by decide)
    · exact (ZMod.isUnit_iff_coprime 13 16).mpr (by decide)
  · intro i
    fin_cases i <;> decide

-- The triple (1, 1, 21) reduces to (1, 1, 1) modulo four and (1, 1, 3) modulo nine.
-- Squaring 0 through 18 gives these residues (the remaining inputs are their negatives).
private def weights36 : Fin 8 → ZMod 36 := ![0, 1, 4, 9, 13, 16, 25, 28]

set_option maxRecDepth 2048 in
example : ¬ HasWeightedZeroSumSubseq (squareSet 36) (![1, 1, 21] : Fin 3 → ZMod 36) := by
  classical
  intro h
  obtain ⟨J, ⟨j, hj⟩, w, hw, hsum⟩ := hasWeightedZeroSumSubseq_iff.mp h
  have hsquares : ∀ y : ZMod 36, ∃ a : Fin 8, y ^ 2 = weights36 a := by decide
  have hweight (i : Fin 3) : ∃ a : Fin 8, weights36 a = if i ∈ J then w i else 0 := by
    by_cases hi : i ∈ J
    · obtain ⟨-, y, hy⟩ := mem_squareSet_iff.mp (hw i hi)
      obtain ⟨a, ha⟩ := hsquares y
      exact ⟨a, by rw [ite_eq_left hi, hy, ha]⟩
    · exact ⟨0, by rw [ite_eq_right hi]; decide⟩
  choose a ha using hweight
  have hzero : (∑ i : Fin 3, weights36 (a i) * (![1, 1, 21] : Fin 3 → ZMod 36) i) = 0 := by
    simpa only [ha, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter] using hsum
  have hcheck : ∀ a b c : Fin 8, weights36 a + weights36 b + weights36 c * 21 = 0 →
      weights36 a = 0 ∧ weights36 b = 0 ∧ weights36 c = 0 := by decide
  obtain ⟨h₀, h₁, h₂⟩ := hcheck (a 0) (a 1) (a 2)
    (by simpa [Fin.sum_univ_succ, add_assoc] using hzero)
  have hz : weights36 (a j) = 0 := by fin_cases j; exacts [h₀, h₁, h₂]
  exact (mem_squareSet_iff.mp (hw j hj)).1 (by simpa only [ha, ite_eq_left hj] using hz)

example : 4 ≤ weightedDavenport (zmodWeightReps (squareSet 36)) (ZMod 36) := by
  exact weightedDavenport_squareSet_evenSquare_lowerBound 36 (by decide) ⟨18, rfl⟩ ⟨6, rfl⟩
