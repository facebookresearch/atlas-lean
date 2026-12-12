/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.NeuralNetworks.BarronSpace
public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
public import Mathlib.MeasureTheory.Integral.Prod
public import MathlibExt.Probability.Statistics.Resampling.BootstrapMeanCLT
public import CSLibExt.ComputerScience.MeanFieldRepresentation

/-!
# Mean-field representation of two-layer neural networks

Integral representations and empirical networks. The risk functional `meanFieldRisk` is defined in
`CSLibExt.ComputerScience.MeanFieldRepresentation`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CSLibExt.MachineLearning.NeuralNetworks

/-- A probability parameter measure represents its mean-field network when the neuron output is
integrable in the parameter for almost every input under the input measure `ρ`. -/
theorem isMeanFieldRepresentation_meanFieldNetwork {Θ X : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] (Φ : Θ × X → ℝ) (ρ : Measure X) (μ : Measure Θ)
    (hμ : IsProbabilityMeasure μ) (hInt : ∀ᵐ x ∂ρ, Integrable (fun θ ↦ Φ (θ, x)) μ) :
    IsMeanFieldRepresentation Φ ρ (meanFieldNetwork Φ μ) μ :=
  ⟨hμ, hInt.mono fun _ hx ↦ ⟨hx, rfl⟩⟩

/-- For positive width `m` and parameters `θ₀, θ₁, …`, the empirical law of `θ₀, …, θ_{m-1}`
(`ProbabilityTheory.empiricalLaw θ m`) is a probability measure, every neuron output is
integrable against it, and the mean-field network at it is the normalized finite sum
`(1/m) ∑_{j < m} Φ(θⱼ, x)`. -/
theorem meanFieldNetwork_empiricalLaw {Θ X : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [MeasurableSpace X] (Φ : Θ × X → ℝ) (θ : ℕ → Θ) {m : ℕ}
    (hm : 0 < m) :
    IsProbabilityMeasure (ProbabilityTheory.empiricalLaw θ m) ∧
      ∀ x : X, Integrable (fun η ↦ Φ (η, x)) (ProbabilityTheory.empiricalLaw θ m) ∧
        meanFieldNetwork Φ (ProbabilityTheory.empiricalLaw θ m) x =
          (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, Φ (θ j, x) :=
  ⟨ProbabilityTheory.isProbabilityMeasure_empiricalLaw θ hm, fun x ↦
    ⟨ProbabilityTheory.integrable_empiricalLaw θ m _,
      ProbabilityTheory.integral_empiricalLaw θ m (fun η ↦ Φ (η, x))⟩⟩

end CSLibExt.MachineLearning.NeuralNetworks
