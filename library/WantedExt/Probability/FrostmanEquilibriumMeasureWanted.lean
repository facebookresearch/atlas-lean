/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.Support
public import MathlibExt.Probability.WeightedLogarithmicEnergy

/-!
# Frostman's theorem for the weighted logarithmic energy

Existence, uniqueness and compact support of the equilibrium measure of an admissible external
field on a closed subset of the plane of positive logarithmic capacity, the Frostman
(Euler–Lagrange) inequalities for its logarithmic potential, and the converse uniqueness
criterion.
-/

open MeasureTheory
open WantedExt.Probability.LogarithmicPotential WantedExt.Probability.WeightedLogarithmicEnergy

namespace WantedExt.Probability.FrostmanEquilibriumMeasure

/-- **Frostman theorem and Euler–Lagrange characterization of the equilibrium measure.**
Let `Σ₀ ⊆ ℂ` be closed of positive logarithmic capacity and let `V : Σ₀ → (-∞, +∞]` be an
admissible external field, with weighted logarithmic energy `I_V` on the Borel probability
measures `𝒫(Σ₀)`. For `μ ∈ 𝒫(Σ₀)` write `Uμ(x) = -∫ log |x - y| dμ(y)` for the logarithmic
potential and `supp μ` for the support, both of the pushforward of `μ` to `ℂ`.
*Quasi-everywhere* on a set means at every point of it outside a Borel set `E ⊆ ℂ` of zero
logarithmic capacity, that is, a Borel set without positive logarithmic capacity.

1. There is a unique minimizer `μ_V` of `I_V` on `𝒫(Σ₀)`; its energy `I_V(μ_V)` is finite, and
   its support `S_V` is a compact subset of `{x ∈ Σ₀ : V(x) < ∞}` of positive logarithmic
   capacity.
2. The modified Robin constant `c_V = I_V(μ_V) - (1/2) ∫ V dμ_V` is real, and
   `U_{μ_V}(x) + V(x)/2 ≥ c_V` quasi-everywhere on `Σ₀`, `U_{μ_V}(x) + V(x)/2 ≤ c_V` for every
   `x ∈ S_V`; hence `U_{μ_V} + V/2 = c_V` quasi-everywhere on `S_V`.
3. Conversely, a compactly supported `μ ∈ 𝒫(Σ₀)` of finite logarithmic energy with
   `Uμ + V/2 ≥ C` quasi-everywhere on `Σ₀` and `Uμ + V/2 ≤ C` on `supp μ` for some real `C`
   is the minimizer `μ_V`, and `C = c_V`.

Sums and products are in `EReal`, where `x + ⊤ = ⊤` for `x ≠ ⊥`; the integral `∫ V dμ` is the
extended integral of the positive part minus that of the negative part.

Sources: E. B. Saff and V. Totik, *Logarithmic Potentials with External Fields*, Grundlehren
der mathematischen Wissenschaften 316, Springer (1997), Chapter I, Theorem 1.3 and
Theorem 3.3 (with `Q = V/2`), https://doi.org/10.1007/978-3-662-03329-6; S. Serfaty,
*Coulomb Gases and Ginzburg–Landau Vortices*, Zurich Lectures in Advanced Mathematics,
EMS (2015), Chapter 2, Theorem 2.1, https://doi.org/10.4171/152. -/
public theorem_wanted frostman_equilibrium_measure (S : Set ℂ) (hS : IsClosed S)
    (hcap : HasPositiveLogarithmicCapacity S) (V : S → EReal)
    (hV : IsAdmissibleExternalField S V) :
    let I := (weightedLogarithmicEnergy S hS hcap V hV).val
    let push : ProbabilityMeasure S → Measure ℂ := fun μ => (μ : Measure S).map Subtype.val
    let W : ProbabilityMeasure S → S → EReal := fun μ x =>
      logarithmicPotential (push μ) (x : ℂ) + ((1 / 2 : ℝ) : EReal) * V x
    let robin : ProbabilityMeasure S → EReal := fun μ =>
      I μ - ((1 / 2 : ℝ) : EReal) * extendedIntegral V (μ : Measure S)
    -- 1. existence, uniqueness, finite energy and compact support
    (∃! μ : ProbabilityMeasure S, IsEquilibriumMeasure S I μ) ∧
    (∀ μ : ProbabilityMeasure S, IsEquilibriumMeasure S I μ →
      I μ ≠ ⊤ ∧ I μ ≠ ⊥ ∧ IsCompact (push μ).support ∧
      (push μ).support ⊆ Subtype.val '' {x : S | V x < ⊤} ∧
      HasPositiveLogarithmicCapacity (push μ).support) ∧
    -- 2. Frostman (Euler–Lagrange) inequalities
    (∀ μ : ProbabilityMeasure S, IsEquilibriumMeasure S I μ →
      ∃ c : ℝ, robin μ = c ∧
        (∃ E : Set ℂ, MeasurableSet E ∧ ¬ HasPositiveLogarithmicCapacity E ∧
          ∀ x : S, (x : ℂ) ∉ E → (c : EReal) ≤ W μ x) ∧
        (∀ x : S, (x : ℂ) ∈ (push μ).support → W μ x ≤ c) ∧
        (∃ E : Set ℂ, MeasurableSet E ∧ ¬ HasPositiveLogarithmicCapacity E ∧
          ∀ x : S, (x : ℂ) ∈ (push μ).support → (x : ℂ) ∉ E → W μ x = c)) ∧
    -- 3. uniqueness criterion
    (∀ μ : ProbabilityMeasure S, IsCompact (push μ).support →
      logarithmicEnergy (push μ) ≠ ⊤ → logarithmicEnergy (push μ) ≠ ⊥ →
      ∀ C : ℝ,
        (∃ E : Set ℂ, MeasurableSet E ∧ ¬ HasPositiveLogarithmicCapacity E ∧
          ∀ x : S, (x : ℂ) ∉ E → (C : EReal) ≤ W μ x) →
        (∀ x : S, (x : ℂ) ∈ (push μ).support → W μ x ≤ C) →
        IsEquilibriumMeasure S I μ ∧ robin μ = C)

end WantedExt.Probability.FrostmanEquilibriumMeasure
