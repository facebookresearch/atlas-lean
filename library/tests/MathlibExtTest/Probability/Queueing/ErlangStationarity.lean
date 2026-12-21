/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Queueing.ErlangStationarity
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! # Checks of the Erlang loss law and the capacity recursion -/

open ProbabilityTheory Matrix Finset

-- Two circuits at offered load two. A departure from the full state has rate two, not one.
private abbrev Q : Matrix (Fin 3) (Fin 3) ℝ := !![-2, 2, 0; 1, -3, 2; 0, 2, -2]

private lemma rates : IsRateMatrix Q := by
  constructor
  · intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [Q] at *
  · intro i; fin_cases i <;> norm_num [Q, Fin.sum_univ_succ]

example : Q.IsIndecomposable ∧ ∀ t : ℝ, 0 ≤ t →
    ![(1 / 5 : ℝ), 2 / 5, 2 / 5] ᵥ* ctmcTransition Q t = ![1 / 5, 2 / 5, 2 / 5] := by
  have h := erlang_loss_stationarity 2 (arrival := 2) (service := 1) (by norm_num) (by norm_num)
    rates (by intro k; fin_cases k <;> norm_num [Q])
    (by intro k; fin_cases k <;> norm_num [Q])
    (by intro i j hn hf hb; fin_cases i <;> fin_cases j <;> norm_num [Q] at *)
  obtain ⟨_, _, _, hstat, hirr, _⟩ := h
  refine ⟨(hirr (by norm_num)).1, ?_⟩
  have he : (fun i : Fin 3 ↦ ((2 / 1 : ℝ) ^ i.val / i.val.factorial) /
      ∑ j ∈ range (2 + 1), (2 / 1 : ℝ) ^ j / j.factorial) = ![1 / 5, 2 / 5, 2 / 5] := by
    funext i; fin_cases i <;> norm_num [sum_range_succ, Nat.factorial]
  simpa only [he] using hstat

-- Zero circuits and zero load give full-state mass one, while every positive capacity gives zero.
example :
    let B := fun k : ℕ ↦ ((0 : ℝ) ^ k / k.factorial) /
      ∑ j ∈ range (k + 1), (0 : ℝ) ^ j / j.factorial
    B 0 = 1 ∧ ∀ k, B (k + 1) = 0 := by
  have hQ : IsRateMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ) := ⟨by simp, by simp⟩
  have h := erlang_loss_stationarity 0 (arrival := 0) (service := 1) (by norm_num) (by norm_num)
    hQ (fun k ↦ k.elim0) (fun k ↦ k.elim0) (by simp)
  obtain ⟨_, _, _, _, _, _, hbase, _, hzero⟩ := h
  constructor
  · simpa only [zero_div] using hbase
  · simpa only [zero_div] using hzero (by norm_num)
