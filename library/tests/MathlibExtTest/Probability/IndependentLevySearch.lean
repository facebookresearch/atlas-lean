/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LazyPowerLaw
import MathlibExt.Probability.IndependentSearch

open MeasureTheory ProbabilityTheory
open scoped ENNReal

example : lazyPowerLaw 2 (by norm_num) 0 = (2 : ℝ≥0∞)⁻¹ := lazyPowerLaw_zero ..

example : lazyPowerLaw 2 (by norm_num) 1 = (2 : ℝ≥0∞)⁻¹ *
    (∑' j : ℕ, ENNReal.ofReal ((((j + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹))⁻¹ := by
  simpa using lazyPowerLaw_succ 2 (by norm_num) 0

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : Fin 3 => μ).real {x : Fin 3 → Ω | ∀ i, x i ∉ (Set.univ : Set Ω)} = 0 := by
  rw [independent_miss_probability μ MeasurableSet.univ]
  simp

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : Fin 0 => μ).real {x : Fin 0 → Ω | ∀ i, x i ∉ (Set.univ : Set Ω)} = 1 := by
  rw [independent_miss_probability μ MeasurableSet.univ, pow_zero]
