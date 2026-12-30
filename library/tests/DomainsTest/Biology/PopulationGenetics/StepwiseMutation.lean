/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.StepwiseMutation

open MeasureTheory ProbabilityTheory Real
open MathlibExt.Biology.PopulationGenetics.StepwiseMutation

-- Without mutations the state is unchanged, while a single mutation is a fair sign.
example : walkKernel 0 = Measure.dirac 0 := rfl

example : (walkKernel 1).real {(-1 : ℤ)} = 1 / 2 := by
  change ((bernoulliMeasure 1 (-1 : ℤ) ⟨1 / 2, by constructor <;> norm_num⟩).convPow 1).real _ = _
  rw [Measure.convPow_one, bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
  norm_num

-- The shared time has its prescribed law, regardless of the mutation rate.
example (θ : ℝ) : (pairLaw θ).fst = expMeasure 1 := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  rw [pairLaw, Measure.fst_compProd]

-- At θ = 4 the coincidence probability is 1/3 for every ancestral state.
example (a : ℤ) : (pairLaw 4).real {p | a + p.2.1 = a + p.2.2} = 1 / 3 := by
  obtain ⟨hp, hi⟩ := identity_in_state 4 (by norm_num) a
  rw [hp, hi, show (1 + 2 * 4 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
