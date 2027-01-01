/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PACBayesExpMoment

/-! Tests for the PAC-Bayes bound from an exponential moment. -/

@[expose] public section

open MeasureTheory InformationTheory
open scoped ENNReal
open MathlibExt.Probability.PACBayes

namespace MathlibExtTest.Probability.PACBayesExpMoment

/-- A constant function `f = a` has exponential moment `e^a` under probability measures, so the
theorem applies with `B = e^a`. -/
example {𝒮 Θ : Type*} [MeasurableSpace 𝒮] [MeasurableSpace Θ] (P : Measure 𝒮)
    [IsProbabilityMeasure P] (π : Measure Θ) [IsProbabilityMeasure π] (a : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    P {_S | ¬ ∀ ρ : Measure Θ, IsProbabilityMeasure ρ → klDiv ρ π ≠ ⊤ →
        Integrable (fun _ : Θ => a) ρ →
        ∫ _θ, a ∂ρ ≤ (klDiv ρ π).toReal + Real.log (Real.exp a / δ)} ≤ ENNReal.ofReal δ :=
  pacBayes_of_lintegral_exp_le P π (f := fun _ _ => a) measurable_const (Real.exp_pos a) hδ
    (by simp [lintegral_const, measure_univ])

end MathlibExtTest.Probability.PACBayesExpMoment
