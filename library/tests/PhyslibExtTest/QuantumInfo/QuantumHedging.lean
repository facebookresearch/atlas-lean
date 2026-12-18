/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.QuantumHedging
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open PhyslibExt.QuantumInfo.QuantumHedging
namespace PhyslibExtTest.QuantumInfo.QuantumHedging

private lemma single_value : Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
  rw [Real.cos_pi_div_eight, div_pow, Real.sq_sqrt (by positivity)]; norm_num

-- No qubit channel wins a single round for certain; the identity reaches the sharp bound.
example (Φ : CPTPMap Qubit Qubit) : singlePass Φ ≤ (2 + Real.sqrt 2) / 4 ∧ singlePass Φ < 1 := by
  have bound := single_optimum.1.2 (Set.mem_range_self Φ)
  exact ⟨bound.trans_eq single_value, bound.trans_lt single_optimum.2.2⟩
example : singlePass CPTPMap.id = (2 + Real.sqrt 2) / 4 := single_optimum.2.1.trans single_value

-- The hedging gate acts on the received pair: only the all-zero word changes sign.
example (i j : Qubit × Qubit) : phaseFlip.val i j =
    if i = j then (if i = (0, 0) then -1 else 1) else 0 := by
  simp [phaseFlip, Matrix.diagonal_apply]

-- Both tests keep their own outcomes: the probability of an equal pair is zero.
example : jointProbability phaseFlip false false + jointProbability phaseFlip true true = 0 := by
  simp [perfect_hedging]
example : jointProbability phaseFlip false true + jointProbability phaseFlip true false = 1 := by
  norm_num [perfect_hedging]
-- The first test now passes only half the time, not with its single-test optimal probability.
example : jointProbability phaseFlip true false + jointProbability phaseFlip true true = 1 / 2 := by
  norm_num [perfect_hedging]

-- Two independent identity responses are optimal for the individual tests, but there is a
-- strictly positive probability that both fail. The unitary acting jointly removes it.
example : jointProbability 1 false false = (3 - 2 * Real.sqrt 2) / 8 ∧
    jointProbability phaseFlip false false < jointProbability 1 false false := by
  constructor
  · rw [identity_double_failure.1, single_optimum.2.1, single_value]
    nlinarith only [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  · simpa only [perfect_hedging, ite_true] using identity_double_failure.2

end PhyslibExtTest.QuantumInfo.QuantumHedging
