/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.F1Threshold
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for the F1 score of expected counts

* For the probabilities $(1/2, 1/5, 1/10)$, the set $\{0\}$ has the F1 score of expected counts
  $5/9$, the same value as from the expected counts $\mathrm{TP} = 1/2$, $\mathrm{FP} = 1/2$ and
  $\mathrm{FN} = 3/10$; adding the item of probability $1/5 < 5/18$ lowers it.
* For the same probabilities, every maximizer is $\{0\}$: the largest value is $5/9$, and the items
  $1$ and $2$ lie below the threshold $5/18$.
* For $50$ items that are positive with the same probability $1/100$, marking every item positive
  gives the largest value $2/101$, below $1/50$.
* The empty set has the value $0$.

The second example assumes that $M$ is a maximizer for the probabilities $(1/2, 1/5, 1/10)$; the
other examples have no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.F1Threshold

open Finset Cslib.MachineLearning.F1Threshold

-- The value of the set `{0}` for the probabilities `(1/2, 1/5, 1/10)`.
private theorem value_zero : expectedF1 ![(1 / 2 : ℝ), 1 / 5, 1 / 10] {0} = 5 / 9 := by
  simp [expectedF1, Fin.sum_univ_three]
  norm_num

example : expectedF1 ![(1 / 2 : ℝ), 1 / 5, 1 / 10] {0} = 5 / 9 ∧
    expectedF1 ![(1 / 2 : ℝ), 1 / 5, 1 / 10] {0} = 2 * (1 / 2) / (2 * (1 / 2) + 1 / 2 + 3 / 10) ∧
    expectedF1 ![(1 / 2 : ℝ), 1 / 5, 1 / 10] (insert 1 {0}) <
      expectedF1 ![(1 / 2 : ℝ), 1 / 5, 1 / 10] {0} := by
  refine ⟨value_zero, ?_, ?_⟩
  · rw [expectedF1_eq_counts]
    simp [Fin.sum_univ_three]
    norm_num
  · have hP : (0 : ℝ) < ∑ k, ![(1 / 2 : ℝ), 1 / 5, 1 / 10] k := by
      simp [Fin.sum_univ_three]; norm_num
    have h := (expectedF1_insert hP (S := {0}) (j := 1) (by decide)).1
    rw [value_zero] at h ⊢
    by_contra hge
    push Not at hge
    rcases hge.lt_or_eq with hlt | heq
    · have := h.1 hlt
      norm_num at this
    · have h2 := (expectedF1_insert hP (S := {0}) (j := 1) (by decide)).2
      rw [value_zero] at h2
      have := h2.1 heq.symm
      norm_num at this

example (M : Finset (Fin 3))
    (hM : ∀ S, expectedF1 ![(1 / 2 : ℝ), 1 / 5, 1 / 10] S ≤
      expectedF1 ![(1 / 2 : ℝ), 1 / 5, 1 / 10] M) : M = {0} := by
  set p : Fin 3 → ℝ := ![1 / 2, 1 / 5, 1 / 10]
  have hP : (0 : ℝ) < ∑ k, p k := by simp [p, Fin.sum_univ_three]; norm_num
  obtain ⟨-, hthr⟩ := maximizer_threshold hP
  obtain ⟨hin, hout, -⟩ := hthr M hM
  have hge : 5 / 9 ≤ expectedF1 p M := value_zero ▸ hM {0}
  -- every value is below `1`, since every probability is at most `1/2`
  have hlt : expectedF1 p M < 1 := by
    have hD : (0 : ℝ) < M.card + ∑ k, p k := by
      have : (0 : ℝ) ≤ M.card := Nat.cast_nonneg _
      linarith
    have hS : ∑ k ∈ M, p k ≤ ∑ _k ∈ M, (1 / 2 : ℝ) :=
      sum_le_sum fun k _ => by fin_cases k <;> norm_num [p]
    have hsum : ∑ k, p k = 4 / 5 := by simp [p, Fin.sum_univ_three]; norm_num
    rw [expectedF1, div_lt_one hD, hsum]
    simp only [sum_const, nsmul_eq_mul] at hS
    linarith
  have hp0 : p 0 = 1 / 2 := rfl
  have hp1 : p 1 = 1 / 5 := rfl
  have hp2 : p 2 = 1 / 10 := rfl
  have h0 : (0 : Fin 3) ∈ M := hin 0 (by rw [hp0]; linarith)
  have h1 : (1 : Fin 3) ∉ M := hout 1 (by rw [hp1]; linarith)
  have h2 : (2 : Fin 3) ∉ M := hout 2 (by rw [hp2]; linarith)
  ext k
  fin_cases k
  · simpa using h0
  · simpa using h1
  · simpa using h2

example : (∀ S : Finset (Fin 50), expectedF1 (fun _ : Fin 50 => (1 / 100 : ℝ)) S ≤
      expectedF1 (fun _ : Fin 50 => (1 / 100 : ℝ)) univ) ∧
    expectedF1 (fun _ : Fin 50 => (1 / 100 : ℝ)) univ = 2 / 101 ∧ (2 / 101 : ℝ) < 1 / 50 := by
  obtain ⟨h1, h2⟩ := uninformative (ι := Fin 50) (π := 1 / 100) (by norm_num)
  refine ⟨h1, ?_, by norm_num⟩
  rw [h2]
  norm_num

example (p : Fin 3 → ℝ) : expectedF1 p ∅ = 0 := by
  simp [expectedF1]

end CSLibExtTest.MachineLearning.F1Threshold
