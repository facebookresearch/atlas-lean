/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Queueing.FiniteSourceArrival
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Calendar-time and failure-epoch probabilities are different -/

open ProbabilityTheory Matrix

private noncomputable abbrev two : Fin 3 → ℝ := ![1 / 5, 2 / 5, 2 / 5]
private noncomputable abbrev oneMachine : Fin 2 → ℝ := ![1 / 2, 1 / 2]

private lemma two_stationary : two ᵥ* finiteSourceRateMatrix 2 1 1 = 0 := by
  funext i; fin_cases i <;> norm_num [two, finiteSourceRateMatrix, vecMul, dotProduct,
    Fin.sum_univ_succ]

private lemma one_stationary : oneMachine ᵥ* finiteSourceRateMatrix 1 1 1 = 0 := by
  funext i; fin_cases i <;> norm_num [oneMachine, finiteSourceRateMatrix, vecMul, dotProduct,
    Fin.sum_univ_succ]

-- With unit rates and two machines, the repairer is empty 1/5 of the time but is seen empty
-- at half of the failures. The failure rate is 4/5 per unit time.
example :
    let F := fun i : Fin 2 ↦ (2 - (i : ℝ)) * two i.castSucc
    (∑ i, F i) = 4 / 5 ∧ F 0 / (∑ i, F i) = 1 / 2 ∧ two 0 < F 0 / (∑ i, F i) := by
  intro F
  have h := finite_source_arrival_law 1 (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    (p := two) (by intro i; fin_cases i <;> norm_num [two]) (by norm_num [two, Fin.sum_univ_succ])
    two_stationary (q := oneMachine) (by intro i; fin_cases i <;> norm_num [oneMachine])
    (by norm_num [oneMachine, Fin.sum_univ_succ]) one_stationary
  obtain ⟨harrival, _, _, hrepair, _⟩ := h
  have hr : ∑ i, F i = 4 / 5 := by
    simpa only [F, show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num, one_mul, mul_one,
      show 1 - two 0 = 4 / 5 by norm_num [two]] using hrepair
  have he : F 0 / (∑ i, F i) = 1 / 2 := by simpa [F, oneMachine] using harrival 0
  exact ⟨hr, he, by rw [he]; norm_num [two]⟩
