/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GeneralizationBounds.BernsteinClass
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.NormNum

/-! # Tests for the Bernstein class condition -/

open MeasureTheory CSLibExt.MachineLearning.GeneralizationBounds

namespace CSLibExtTest.MachineLearning.GeneralizationBounds

private def loss (h : Bool) (_ : Unit) : ℝ := if h then 1 else -3

-- Excess loss is 4 at the nonoptimal hypothesis, independent of the example.
-- Its variance is zero, but its second moment is 16, so B = 4 is the threshold at β = 1.
example : BernsteinClassCondition (Measure.dirac ()) loss false 4 1 := by
  refine ⟨by norm_num, by norm_num [Set.mem_Ioc], ?_, ?_, ?_⟩
  · intro h
    exact ⟨measurable_const, integrable_const _⟩
  · intro h
    cases h <;> norm_num [risk, loss]
  · intro h
    refine ⟨?_, ?_⟩
    · change MemLp (fun _ : Unit => loss h () - loss false ()) 2 (Measure.dirac ())
      exact memLp_const _
    · cases h <;> norm_num [loss, Real.rpow_one]

example : ¬ BernsteinClassCondition (Measure.dirac ()) loss false 3 1 := by
  intro h
  have hm := (h.2.2.2.2 true).2
  norm_num [loss, Real.rpow_one] at hm

example : ¬ BernsteinClassCondition (Measure.dirac ()) loss true 4 1 := by
  intro h
  have hm := h.2.2.2.1 false
  norm_num [risk, loss] at hm

example : ¬ BernsteinClassCondition (Measure.dirac ()) loss false 0 1 := fun h =>
  (lt_irrefl _ h.1).elim

example : ¬ BernsteinClassCondition (Measure.dirac ()) loss false 4 0 := fun h =>
  (lt_irrefl _ h.2.1.1).elim

example : ¬ BernsteinClassCondition (Measure.dirac ()) loss false 4 2 := fun h =>
  (by norm_num : ¬ (2 : ℝ) ≤ 1) h.2.1.2

private noncomputable def half : unitInterval := ⟨1 / 2, by norm_num [Set.mem_Icc]⟩

private def variableLoss (h x : Bool) : ℝ := if h && x then 4 else 0

-- Now `E[g²] = 8` and `(E[g])² = 4`: squaring the mean would incorrectly accept B = 3.
example : ¬ BernsteinClassCondition (ProbabilityTheory.bernoulliMeasure true false half)
    variableLoss false 3 1 := by
  intro h
  have hm := (h.2.2.2.2 true).2
  norm_num [ProbabilityTheory.integral_bernoulliMeasure, half, variableLoss, Real.rpow_one] at hm

end CSLibExtTest.MachineLearning.GeneralizationBounds
