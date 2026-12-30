/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.WeakestStepChoice
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for the choice of a solution by its weakest step

* With three steps, the scores $(9/10, 9/10, 9/10)$ have a larger smallest step score than
  $(85/100, 1, 1)$, although their product $729/1000$ is below $85/100$.

The example has no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.WeakestStepChoice

open Finset Cslib.MachineLearning.VerifiableRewards.WeakestStepChoice

/-- With three steps, the scores $(9/10, 9/10, 9/10)$ have a larger smallest step score than
$(85/100, 1, 1)$, although their product $729/1000$ is below $85/100$. -/
example :
    weakest (![85 / 100, 1, 1] : Fin 3 → ℝ) < weakest (![9 / 10, 9 / 10, 9 / 10] : Fin 3 → ℝ) ∧
    ∏ t, (![9 / 10, 9 / 10, 9 / 10] : Fin 3 → ℝ) t = 729 / 1000 ∧
    ∏ t, (![85 / 100, 1, 1] : Fin 3 → ℝ) t = 85 / 100 := by
  refine ⟨?_, by simp [Fin.prod_univ_three]; norm_num, by simp [Fin.prod_univ_three]⟩
  simp only [weakest]
  rw [Finset.inf'_lt_iff]
  refine ⟨0, mem_univ 0, ?_⟩
  rw [Finset.lt_inf'_iff]
  intro t _
  fin_cases t <;> simp <;> norm_num

end CSLibExtTest.MachineLearning.VerifiableRewards.WeakestStepChoice
