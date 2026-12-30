/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.Mixture

open MeasureTheory ProbabilityTheory.SizeDependentBranching.Splitting
open scoped ENNReal

-- Shape one gives the usual exponential integral.
example {s : ℝ} (hs : 0 < s) :
    (∫⁻ v in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * v)))) =
      ENNReal.ofReal s⁻¹ := by
  simpa using gamma_power (m := 1) (by decide) hs
