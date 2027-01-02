/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.UpfrontAuditing
import Mathlib.Tactic

/-! Examples for auditing the first tasks.

Two tasks, one audit, so the audited fraction is $1/2$. Every hypothesis of the theorems used is
proved:

* auditing the first task gives red the winning probability $p (1 - p)$, auditing the second one
  gives $p$;
* red's best winning probability against the first task is $1/4$, at the attack rate $1/2$, so
  the auditor wins with probability at least $3/4$;
* against an audit set drawn uniformly at random, red's best attack rate is $1$, with winning
  probability $1/2$. -/

namespace CSLibExtTest.MachineLearning.UpfrontAuditing

open Finset Cslib.MachineLearning.UpfrontAuditing

/-- Auditing the first of two tasks: red wins with probability $p (1 - p)$. -/
example (p : ℝ) : redWinProb {0} p 2 = p * (1 - p) := by
  rw [redWinProb_eq]
  simp [sum_range_succ]

/-- Auditing the second of two tasks: red wins with probability $p$. -/
example (p : ℝ) : redWinProb {1} p 2 = p := by
  rw [redWinProb_eq]
  simp [sum_range_succ]

/-- Red's best winning probability against the first of two tasks is $1/4$, at the rate $1/2$. -/
example : IsGreatest ((fun p => redWinProb (range 1) p 2) '' Set.Icc 0 1) (1 / 4) ∧
    redWinProb (range 1) (1 / 2) 2 = 1 / 4 := by
  have h := isGreatest_redWinProb_range (k := 1) (N := 2) one_pos one_lt_two (c := 1 / 2)
    (by norm_num)
  have hc : ((1 : ℝ) - 1 / 2) * (1 / 2) ^ ((1 / 2 : ℝ) / (1 - 1 / 2)) = 1 / 4 := by
    rw [show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num, Real.rpow_one]
    norm_num
  have hp : (1 : ℝ) - (1 / 2) ^ ((1 : ℝ) / ((2 : ℕ) - (1 : ℕ))) = 1 / 2 := by
    rw [show (1 : ℝ) / ((2 : ℕ) - (1 : ℕ)) = 1 by norm_num, Real.rpow_one]
    norm_num
  rw [hc, hp] at h
  exact h

/-- Against a uniformly random audit set of one of two tasks, red's best winning probability is
$1/2$, at the attack rate $1$. -/
example : IsGreatest ((fun p : ℝ => (1 - 1 / 2) * (1 - (1 - p) ^ 2)) '' Set.Icc 0 1) (1 - 1 / 2) :=
  (isGreatest_random_and_lt (k := 1) (N := 2) one_pos one_lt_two (c := 1 / 2)
    (by norm_num)).1

/-- The mean over the two audit sets of one task is the formula for a random audit set. -/
example (p : ℝ) : (∑ S ∈ (range 2).powersetCard 1, redWinProb S p 2) / (Nat.choose 2 1) =
    (1 - (1 : ℝ) / 2) * (1 - (1 - p) ^ 2) := by
  have h := sum_powersetCard_redWinProb (k := 1) (N := 2) two_pos one_le_two p
  push_cast at h ⊢
  exact h

end CSLibExtTest.MachineLearning.UpfrontAuditing
