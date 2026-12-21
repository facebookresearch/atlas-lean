/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumericalSemigroupsKthPowersExistsFourSquaresLargeParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# Tests for four squares with large nonzero parts
-/

open MetaMathlibExt

example : ∃ f : Fin 4 → ℤ, 2 = ∑ i, f i ^ 2 ∧ (∃ i, f i = 0) ∧ ∀ i, 0 ≤ f i := by
  obtain ⟨C, hC, h⟩ := exists_four_squares_large_parts
  obtain ⟨f, he, hf⟩ := h 2 (by decide)
  norm_num at he
  refine ⟨f, he, ?_, ?_⟩
  · by_contra! hn
    have hb (i : Fin 4) : 1 ≤ f i ^ 2 := by
      have := sq_pos_of_ne_zero (hn i)
      omega
    simp only [Fin.sum_univ_succ] at he
    norm_num at he
    linarith [hb 0, hb 1, hb 2, hb 3]
  intro i
  rcases hf i with hi | hi
  · exact hi.ge
  exact_mod_cast (show (0 : ℝ) ≤ f i from le_trans (by positivity) hi)

private lemma small_square (x : ℤ) (hx : x ^ 2 ≤ 7) :
    x ^ 2 = 0 ∨ x ^ 2 = 1 ∨ x ^ 2 = 4 := by
  have hl : -2 ≤ x := by by_contra! h; nlinarith [show x ≤ -3 by omega]
  have hu : x ≤ 2 := by by_contra! h; nlinarith [show 3 ≤ x by omega]
  interval_cases x <;> decide

example : ∃ C : ℝ, 0 < C ∧ ∃ f : Fin 4 → ℤ,
    7 = ∑ i, f i ^ 2 ∧ ∀ i, Real.sqrt 7 / C ≤ f i := by
  obtain ⟨C, hC, h⟩ := exists_four_squares_large_parts
  obtain ⟨f, he, hf⟩ := h 7 (by decide)
  norm_num at he hf
  refine ⟨C, hC, f, he, fun i => (hf i).resolve_left ?_⟩
  norm_num [Fin.sum_univ_succ] at he
  have hb (j : Fin 4) : f j ^ 2 = 0 ∨ f j ^ 2 = 1 ∨ f j ^ 2 = 4 := by
    apply small_square
    fin_cases j <;> norm_num <;>
      linarith [sq_nonneg (f 0), sq_nonneg (f 1), sq_nonneg (f 2), sq_nonneg (f 3)]
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  intro hi
  have hz : f i ^ 2 = 0 := by simp [hi]
  have nonzero (a b c d : ℤ) (hs : 7 = a + (b + (c + d)))
      (ha : a = 0 ∨ a = 1 ∨ a = 4) (hb : b = 0 ∨ b = 1 ∨ b = 4)
      (hc : c = 0 ∨ c = 1 ∨ c = 4) (hd : d = 0 ∨ d = 1 ∨ d = 4) :
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 := by omega
  obtain ⟨ha, hb', hc, hd⟩ := nonzero _ _ _ _ he h0 h1 h2 h3
  fin_cases i
  · exact ha hz
  · exact hb' hz
  · exact hc hz
  · exact hd hz
