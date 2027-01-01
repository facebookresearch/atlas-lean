/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Kernel.ConditionedStep

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

-- All mass dies: normalization must not manufacture a probability distribution.
example {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    Kernel.conditionedStep (0 : Kernel α α) μ = 0 := by
  change ProbabilityTheory.cond (μ.bind (0 : α → Measure α)) univ = 0
  simp [ProbabilityTheory.cond]

-- With one surviving atom, the step normalizes twice a Dirac mass to that Dirac mass.
example (x : Bool) : Kernel.conditionedStep (Kernel.id : Kernel Bool Bool)
    ((2 : ℝ≥0∞) • Measure.dirac x) = Measure.dirac x := by
  rw [Kernel.conditionedStep_smul _ _ (by norm_num) (by simp)]
  change ProbabilityTheory.cond ((Measure.dirac x).bind Measure.dirac) univ = _
  rw [Measure.bind_dirac, cond_univ]
