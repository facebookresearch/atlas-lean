/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Frequency

/-! Test the zero-count convention and scaling on the boundary. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.LogisticTwoType

open MathlibExt.Probability.LogisticBranching

example : fraction (0, 0) = 0 := by simp [fraction, frequency]

example (K : ℕ) (hK : 0 < K) : frequency (densities K (0, 7)) = 1 := by
  rw [frequency_densities hK]
  norm_num [fraction, frequency]

example (R : Regime) :
    ∀ᶠ K in atTop, ∀ a ∈ tube K (1 / ((K : ℝ) + 2)),
      |R.discreteGenerator K (fun w => w ^ 2) a -
        R.generator (fun w => w ^ 2) (fraction a)| ≤ 1 / 10 :=
  R.eventually_discreteGenerator (by fun_prop)
    (fun K => one_div_le_one_div_of_le (by norm_num) (by simp))
    (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))
    (by norm_num)

end MathlibExtTest.Probability.BranchingProcess.LogisticTwoType
