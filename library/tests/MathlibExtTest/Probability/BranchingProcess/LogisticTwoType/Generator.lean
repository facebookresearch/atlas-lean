/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Generator

/-! Check the expansion at a boundary density for the constant test. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.LogisticTwoType

open MathlibExt.Probability.LogisticBranching

example (K : ℕ) (hK : 0 < K) : densities K (0, K) = (0, 1) := by
  simp [densities, hK.ne']

example (μ : ℕ → Measure ℕ) [∀ K, IsFiniteMeasure (μ K)]
    (hμ : OffspringScaling μ 1 0 1) :
    Tendsto (fun K : ℕ => jumpGenerator (rateMeasure (μ K) (μ K) 1 0 0 K) K
      ((fun _ => (2 : ℝ)) ∘ densities K) (0, K) -
      K * fastDrift 1 (fun _ => 2) (densities K (0, K))) atTop
      (𝓝 (slowGenerator 1 0 0 1 1 0 0 (fun _ => 2) (0, 1))) := by
  refine tendsto_reducedGenerator (m := 1) hμ hμ 0 0 tendsto_id (a := fun K => (0, K))
    ?_ (B := 2) (fun _ => by norm_num) contDiffAt_const
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  simp [densities, hK.ne']

end MathlibExtTest.Probability.BranchingProcess.LogisticTwoType
