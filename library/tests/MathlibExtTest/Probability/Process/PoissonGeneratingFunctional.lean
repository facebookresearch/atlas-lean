/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.PoissonGeneratingFunctional

/-! Tests for the generating functional of marked Poisson arrivals: it is `1` at `g = 1`, and at
`g = 0` it is the probability of no arrival. -/

namespace MathlibExtTest.Probability.Process.PoissonGeneratingFunctional

open MeasureTheory ProbabilityTheory ProbabilityTheory.PoissonProcess
open scoped NNReal

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} {ρ : Measure E}
  [IsProbabilityMeasure ρ] {T : ℕ → Ω → ℝ} {F : ℕ → Ω → E} {r : ℝ≥0}

/-- At `g = 1` the generating functional is `1`. -/
example (hr : 0 < r) (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (hind : iIndepFun T P)
    (hF : ∀ i, HasLaw (F i) ρ P) (hFind : iIndepFun F P)
    (hTF : IndepFun (fun ω i ↦ T i ω) (fun ω i ↦ F i ω) P) (t : ℝ≥0) :
    ∫ ω, ∏ _j ∈ Finset.range (count T t ω), (1 : ℝ) ∂P = 1 := by
  have h := integral_prod_arrivalTime_mark hr hT hind hF hFind hTF (g := fun _ _ ↦ 1)
    measurable_const (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl) t
  simpa using h

/-- At `g = 0` the generating functional is the probability `e^{-r t}` of no arrival by time
`t`. -/
example (hr : 0 < r) (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (hind : iIndepFun T P)
    (hF : ∀ i, HasLaw (F i) ρ P) (hFind : iIndepFun F P)
    (hTF : IndepFun (fun ω i ↦ T i ω) (fun ω i ↦ F i ω) P) (t : ℝ≥0) :
    ∫ ω, (if count T t ω = 0 then (1 : ℝ) else 0) ∂P = Real.exp (-(r * t)) := by
  have h := integral_prod_arrivalTime_mark hr hT hind hF hFind hTF (g := fun _ _ ↦ 0)
    measurable_const (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) t
  simpa [Finset.prod_const, zero_pow_eq] using h

end MathlibExtTest.Probability.Process.PoissonGeneratingFunctional
