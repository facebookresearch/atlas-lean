/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LogarithmicIntegralBound
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Tests for `MathlibExt.Probability.LogarithmicIntegralBound` -/

open MeasureTheory
open scoped ENNReal

namespace MathlibExtTest.Probability.LogarithmicIntegralBound

open WantedExt.Probability

-- The measure need not be finite: the zero function satisfies the bound with `R = 0` for
-- Lebesgue measure on `ℝ`.
example : Integrable (fun x : ℝ ↦ Real.log (1 + ((0 : ℝ → ℝ≥0∞) x).toReal)) volume :=
  (log_integral_bound_consequences volume 0 measurable_zero 0 le_rfl (by simp)).1

-- Where `f` takes the value `∞`, its real value is `0`, so `log (1 + f̄)` vanishes there: the
-- constant function `∞` satisfies the bound with `R = 0`.
example : ∫ a : Unit, Real.log (1 + ((fun _ ↦ ∞ : Unit → ℝ≥0∞) a).toReal) ∂Measure.dirac () ≤ 0 :=
  (log_integral_bound_consequences (Measure.dirac ()) (fun _ ↦ ∞) measurable_const 0 le_rfl
    (by simp)).2.1

-- The hypothesis `0 ≤ R` is needed: for `f = 0`, a Dirac measure and `R = -1`, the bound holds,
-- since `ENNReal.ofReal (-1) = 0`, but the real integral of `log (1 + f̄)`, which is `0`, exceeds
-- `-1`.
example :
    ∫⁻ a : Unit, ENNReal.ofReal (Real.log (1 + ((0 : Unit → ℝ≥0∞) a).toReal)) ∂Measure.dirac () ≤
        ENNReal.ofReal (-1) ∧
      ¬ ∫ a : Unit, Real.log (1 + ((0 : Unit → ℝ≥0∞) a).toReal) ∂Measure.dirac () ≤ -1 := by
  constructor
  · simp
  · norm_num

-- The extended log expectation can be `-∞`: for `f = 0` and a Dirac measure, the integral of
-- `log⁻ f` is `∞`, since `log⁻ 0 = ∞`, while the integral of `log⁺ f` is `0`.
example :
    ((∫⁻ a : Unit, ENNReal.ofReal (Real.posLog ((0 : Unit → ℝ≥0∞) a).toReal)
        ∂Measure.dirac () : ℝ≥0∞) : EReal) -
      ((∫⁻ a : Unit, (if (0 : Unit → ℝ≥0∞) a = 0 then ∞ else
        ENNReal.ofReal (max (-Real.log ((0 : Unit → ℝ≥0∞) a).toReal) 0)) ∂Measure.dirac () :
          ℝ≥0∞) : EReal) = ⊥ := by
  simp

end MathlibExtTest.Probability.LogarithmicIntegralBound
