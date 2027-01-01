/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.AnswerIndependentAdvantages
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for the clipped objective with advantages independent of the answer

* For two answers of old probability $1/2$, advantages $\pm 1$ with probability $1/2$ each and
  $\epsilon = 1/5$, the policy $(7/10, 3/10)$ has the clipped objective $-1/10$.
* With the same data, the policy $(11/20, 9/20)$ maximizes the clipped objective among the policies
  that vanish where the old one does.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.AnswerIndependentAdvantages

open Cslib.MachineLearning Cslib.MachineLearning.VerifiableRewards.AnswerIndependentAdvantages

/-- For two answers of old probability $1/2$, advantages $\pm 1$ with probability $1/2$ each and
$\epsilon = 1/5$, the policy $(7/10, 3/10)$ has the clipped objective $-1/10$. -/
example : clippedObjective (1 / 5) ![(1 : ℝ) / 2, 1 / 2] ![(1 : ℝ), -1] ![(1 : ℝ) / 2, 1 / 2]
    ![(7 : ℝ) / 10, 3 / 10] = -1 / 10 := by
  rw [clippedObjective_eq _ (by simp [Fin.sum_univ_two])
    (fun a => by fin_cases a <;> norm_num) (fun a => by fin_cases a <;> norm_num)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num [abs_of_nonneg, abs_of_nonpos]

/-- With the same data, the policy $(11/20, 9/20)$ maximizes the clipped objective among the
policies that vanish where the old one does. -/
example : IsMaxOn (clippedObjective (1 / 5) ![(1 : ℝ) / 2, 1 / 2] ![(1 : ℝ), -1]
    ![(1 : ℝ) / 2, 1 / 2]) (ClippedRounds.updates ![(1 : ℝ) / 2, 1 / 2])
    ![(11 : ℝ) / 20, 9 / 20] := by
  refine (isMaxOn_clippedObjective_iff (by norm_num) (by simp [Fin.sum_univ_two])
    (by simp [Fin.sum_univ_two]) (fun a => by fin_cases a <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num) ?_).2 fun a => by fin_cases a <;> norm_num
  refine ⟨fun a => by fin_cases a <;> norm_num, by simp [Fin.sum_univ_two]; norm_num,
    fun a h => by fin_cases a <;> norm_num at h⟩

end CSLibExtTest.MachineLearning.VerifiableRewards.AnswerIndependentAdvantages
