/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PFAThreshold
import Mathlib.Tactic.NormNum

/-!
# Tests for strict threshold emptiness

An automaton on one letter that moves from the start state to the accepting state with probability
$1/2$: the word of length two is accepted with probability $3/4$, so the strict cut-point language
of the threshold $1/2$ is nonempty, while that of $1$ is empty. No example assumes a hypothesis.
-/

@[expose] public section

open Cslib.Algorithms.Lean.MarkovDecision

namespace CSLibExtTest.Algorithms.Lean.MDP.PFAThreshold

/-- From the start state, stay or move to the accepting state with probability $1/2$ each; the
accepting state is absorbing. -/
def halfStep : PFA Unit Bool where
  trans _ := Matrix.of fun p q => if p then (if q then 1 else 0) else 1 / 2
  start := false
  accept := true
  nonneg _ p q := by cases p <;> cases q <;> norm_num
  row_sum _ p := by cases p <;> norm_num
  accept_absorbing _ := by simp

/-- The word of length two is accepted with probability $3/4$. -/
theorem acceptProb_two : halfStep.acceptProb [(), ()] = 3 / 4 := by
  change (halfStep.trans () * (halfStep.trans () * (1 : Matrix Bool Bool ℚ))) false true = 3 / 4
  simp only [Matrix.mul_one, Matrix.mul_apply, Fintype.sum_bool, halfStep, Matrix.of_apply]
  norm_num

/-- The strict cut-point language of the threshold $1/2$ is nonempty. -/
example : ¬ halfStep.StrictThresholdEmpty (1 / 2) :=
  (halfStep.not_strictThresholdEmpty_iff _).2 ⟨[(), ()], by rw [acceptProb_two]; norm_num⟩

/-- The strict cut-point language of the threshold $1$ is empty. -/
example : halfStep.StrictThresholdEmpty 1 :=
  (halfStep.strictThresholdEmpty_iff _).2 halfStep.acceptProb_le_one

end CSLibExtTest.Algorithms.Lean.MDP.PFAThreshold
