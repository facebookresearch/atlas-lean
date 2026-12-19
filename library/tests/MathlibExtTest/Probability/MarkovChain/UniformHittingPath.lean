/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.MarkovChain.UniformHittingPath
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Tactic.NormNum

/-! # Finite-horizon events under the uniform walk's path measure -/

open MeasureTheory MathlibExt.Probability.MarkovChainConstruction

-- The walk starts outside the target and gets two independent opportunities to hit it.
example : (markovChainMeasure (Finset.uniformWalkKernel (fun _ : Bool => {false, true}))
    (Measure.dirac false)).real {ω | ∃ k ≤ 2, ω k = true} = 3 / 4 := by
  rw [show {ω : ℕ → Bool | ∃ k ≤ 2, ω k = true} =
    {ω | ∃ k ≤ 2, ω k ∈ ({true} : Set Bool)} from rfl, Finset.measureReal_hitBy_uniformWalk]
  classical
  norm_num [Finset.uniformHitBy, Finset.expect_eq_sum_div_card]

-- A genuine hold: the path is still at its initial state at time one.
example : (Finset.uniformWalkKernel (fun _ : Bool => ∅) false) {false} = 1 := by
  classical
  simp [Finset.uniformWalkKernel]
