/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.EntropyBudgetPointDensity

open InformationTheory MeasureTheory Real

-- At budget equal to source entropy the optimal point density is one almost surely.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (h : ℝ) :=
  (entropy_budget_point_density μ h h).2 (fun _ => 1)
    ⟨ae_of_all _ (fun _ => one_pos), integrable_const _, integrable_const _, by simp⟩
