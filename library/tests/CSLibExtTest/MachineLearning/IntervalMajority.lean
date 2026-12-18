/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.IntervalMajority
import Mathlib.Tactic

open Cslib.MachineLearning.IntervalMajority Cslib.MachineLearning.WeightedMajority Finset

private def splitVote : Fin 2 → Bool := ![true, false]

-- Equality at the threshold halves a wrong expert; falling strictly below it prevents a cut.
example : step (![1, 7] : Fin 2 → ℝ) (splitVote, false) 0 = 1 / 2 ∧
    step (![1, 8] : Fin 2 → ℝ) (splitVote, false) 0 = 1 := by
  norm_num [step, total, Fin.sum_univ_two, splitVote]

private theorem weights01 (a b : ℝ) : weightOn ![a, b] splitVote false = b ∧
    weightOn ![a, b] splitVote true = a := by
  have F : univ.filter (fun j : Fin 2 => splitVote j = false) = {1} := by decide
  have T : univ.filter (fun j : Fin 2 => splitVote j = true) = {0} := by decide
  simp [weightOn, F, T]

-- The initial tie goes to true. After a false outcome the learner has actually changed its
-- vote: on the next (true) round it errs, although a restarted run would be correct.
example : let w : Fin 2 → ℝ := ![1, 1]
    (run [(splitVote, true)] (run [(splitVote, false)] w).2).1 = 1 ∧
      (run [(splitVote, true)] w).1 = 0 := by
  intro w
  have next : (run [(splitVote, false)] w).2 = ![1 / 2, 1] := by
    funext j; fin_cases j <;> norm_num [run, step, total, Fin.sum_univ_two, splitVote, w]
  rw [next]; norm_num [run, predict, w, (weights01 _ _).1, (weights01 _ _).2]

-- A below-threshold expert keeps its positive weight through repeated incorrect votes
-- while the heavier expert is consistently correct.
example : let w : Fin 2 → ℝ := ![1, 8]
    (run (List.replicate 3 (splitVote, false)) w).2 0 = 1 := by
  intro w
  have fixed : step w (splitVote, false) = w := by
    funext j; fin_cases j <;> norm_num [step, total, splitVote, Fin.sum_univ_two, w]
  simp [List.replicate_succ, run, fixed, w]
