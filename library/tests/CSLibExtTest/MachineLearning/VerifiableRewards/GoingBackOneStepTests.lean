/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.GoingBackOneStep
import Mathlib.Tactic.NormNum

/-!
# Going back one step against starting again: tests

Two steps, each right with probability `1/2`: `8` written steps on average without alarms, `4`
when every wrong step and no right one is noticed, and `16` when every step is erased with
probability `1/2`, twice the cost without alarms, as `1 / (1 - a) = 2`. Edge cases: no step to
write, and steps that are always right.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.GoingBackOneStepTests

open MeasureTheory unitInterval MathlibExt.Probability.FiniteMarkovChain
  MathlibExt.Probability.MarkovChainConstruction
  Cslib.MachineLearning.VerifiableRewards.GoingBackOneStep

-- The probability `1/2`.
private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

-- Its value as a real number.
private theorem coe_half : ((half : I) : ℝ) = 1 / 2 := rfl

-- Without alarms: `8` written steps on average.
example : ∫⁻ ω, ENat.toENNReal (solveTime ω)
    ∂markovChainMeasure (finiteChainKernel (chain 2 half 0 0)) (Measure.dirac 1) =
      ENNReal.ofReal 8 := by
  rw [(lintegral_solveTime_no_alarm_and_all_errors 2 half (by rw [coe_half]; norm_num)).1,
    coe_half]
  norm_num

-- When every wrong step and no right one is noticed: `4`.
example : ∫⁻ ω, ENat.toENNReal (solveTime ω)
    ∂markovChainMeasure (finiteChainKernel (chain 2 half 0 1)) (Measure.dirac 1) =
      ENNReal.ofReal 4 := by
  rw [(lintegral_solveTime_no_alarm_and_all_errors 2 half (by rw [coe_half]; norm_num)).2,
    coe_half]
  norm_num

-- When every step is erased with probability `1/2`: `16`.
example : ∫⁻ ω, ENat.toENNReal (solveTime ω)
    ∂markovChainMeasure (finiteChainKernel (chain 2 half half half)) (Measure.dirac 1) =
      ENNReal.ofReal 16 := by
  rw [lintegral_solveTime 2 half half half (by rw [coe_half]; norm_num)]
  simp only [keepProb, coe_half]
  norm_num

-- With `d = a = 1/2` the factor is `1 / (1 - a) = 2`, and the ratio of the geometric factor is `1`.
example : ∫⁻ ω, ENat.toENNReal (solveTime ω)
    ∂markovChainMeasure (finiteChainKernel (chain 2 half half half)) (Measure.dirac 1) =
      ENNReal.ofReal 2 * ∫⁻ ω, ENat.toENNReal (solveTime ω)
        ∂markovChainMeasure (finiteChainKernel (chain 2 half 0 0)) (Measure.dirac 1) := by
  have h := lintegral_solveTime_eq_mul 2 half half half (by rw [coe_half]; norm_num)
    (by rw [coe_half]; norm_num)
  rw [h.1, h.2.2.2.1 rfl, coe_half]
  norm_num

-- No step to write: the start is a right solution.
example (p a d : I) (hr : 0 < (p : ℝ) * (1 - a)) : ∫⁻ ω, ENat.toENNReal (solveTime ω)
    ∂markovChainMeasure (finiteChainKernel (chain 0 p a d)) (Measure.dirac 1) = 0 := by
  rw [lintegral_solveTime 0 p a d hr]
  simp

-- Steps that are always right, with no false alarm: `H` steps, whatever `d`.
example (H : ℕ) (d : I) : ∫⁻ ω, ENat.toENNReal (solveTime ω)
    ∂markovChainMeasure (finiteChainKernel (chain H 1 0 d)) (Measure.dirac 1) =
      ENNReal.ofReal H := by
  rw [lintegral_solveTime H 1 0 d (by norm_num)]
  simp [keepProb]

end CSLibExtTest.MachineLearning.VerifiableRewards.GoingBackOneStepTests
