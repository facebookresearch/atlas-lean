/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.InvasionRateCoexistence
public import MathlibExt.Probability.Distributions.InverseGamma
public import MathlibExt.Probability.ItoIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Invasion rates in the stochastic nutrient–plankton chain

This module states existence, pathwise uniqueness and the Feller–Markov property for the
nutrient, phytoplankton and zooplankton diffusion. It states the two boundary equilibrium laws
and the three strict-sign regimes: extinction of both plankton, extinction of zooplankton
alone, and convergence to an interior equilibrium at a polynomial rate in total variation.

## References

* [A. Hening, N. T. Hieu, D. H. Nguyen and N. N. Nguyen, *Stochastic nutrient-plankton models*
  (§1.1, Lemma 2.2 and proof of Lemma 3.2, p. 17)][hening2023plankton].
-/

@[expose] public section

noncomputable section

namespace WantedExt.Biology.StochasticNutrientPlankton

open Filter MeasureTheory ProbabilityTheory PopulationDynamics.Invasion
open scoped NNReal ENNReal Topology BoundedContinuousFunction

/-- The closed orthant, indexed in the order nutrient, phytoplankton, zooplankton.

Source: [A. Hening et al., *Stochastic nutrient-plankton models*
(§1.1, (1.3))][hening2023plankton]. -/
abbrev Densities := Fin 3 → ℝ≥0

/-- Coefficients of the nutrient–plankton diffusion. The input and washout are positive,
recycling rates are nonnegative and smaller than the corresponding loss rates, and each
noise coefficient is nonzero (the interior nondegeneracy used in the paper). Both responses
are bounded by a common positive `L`, which also bounds the Euclidean Lipschitz constants
of `(u,v) ↦ Fᵢ(u,v)u`. Nutrient uptake per phytoplankter at zero phytoplankton is nondecreasing
in the nutrient concentration.

Source: [A. Hening et al., *Stochastic nutrient-plankton models* (§1.1, (1.1)–(1.3),
Assumption 1.1, Proposition 1.1 and proof of Theorem 1.4, p. 25)][hening2023plankton]. -/
structure Model where
  /-- Nutrient input. -/
  Λ : ℝ
  /-- Nutrient washout. -/
  α₁ : ℝ
  /-- Phytoplankton loss. -/
  α₂ : ℝ
  /-- Zooplankton loss. -/
  α₃ : ℝ
  /-- Recycling from phytoplankton. -/
  α₄ : ℝ
  /-- Recycling from zooplankton. -/
  α₅ : ℝ
  /-- Multiplicative noise coefficients, in state order. -/
  σ : Fin 3 → ℝ
  /-- Nutrient uptake response. -/
  F₁ : ℝ≥0 → ℝ≥0 → ℝ
  /-- Grazing response. -/
  F₂ : ℝ≥0 → ℝ≥0 → ℝ
  /-- Positive supply and washout. -/
  supply : 0 < Λ ∧ 0 < α₁
  /-- Losses exceed recycling. -/
  recycling : 0 ≤ α₄ ∧ α₄ < α₂ ∧ 0 ≤ α₅ ∧ α₅ < α₃
  /-- The diagonal diffusion matrix is nonsingular in the open orthant. -/
  noise : ∀ i, σ i ≠ 0
  /-- Common bound for the responses and the Lipschitz constants of the uptake functions. -/
  responses : ∃ L : ℝ, 0 < L ∧ ∀ F ∈ ({F₁, F₂} : Set (ℝ≥0 → ℝ≥0 → ℝ)),
    (∀ u v, |F u v| ≤ L) ∧ ∀ u v u' v',
      |F u v * u - F u' v' * u'| ≤
        L * Real.sqrt (((u : ℝ) - u') ^ 2 + ((v : ℝ) - v') ^ 2)
  /-- Monotonicity on the nutrient axis. -/
  uptake : Monotone (fun u => F₁ u 0 * (u : ℝ))

/-- Drift at `(x,y,z)`: nutrient supply and recycling less washout, transfers
`F₁(x,y)xy` from nutrient to phytoplankton and `F₂(y,z)yz` from phytoplankton to zooplankton,
and the two plankton losses.

Source: [A. Hening et al., *Stochastic nutrient-plankton models* ((1.3))][hening2023plankton]. -/
def Model.drift (p : Model) (s : Densities) : Fin 3 → ℝ :=
  let x : ℝ := s 0
  let y : ℝ := s 1
  let z : ℝ := s 2
  let a := p.F₁ (s 0) (s 1) * x * y
  let b := p.F₂ (s 1) (s 2) * y * z
  ![p.Λ - a - p.α₁ * x + p.α₄ * y + p.α₅ * z, a - b - p.α₂ * y, b - p.α₃ * z]

/-- A global solution in the closed orthant from `s`, progressive with almost surely continuous
paths. In each coordinate `i` the drift is `p.drift` and the noise is `σᵢ Sᵢ dWᵢ`. The integral
identity is localized at finite stopping times increasing to infinity almost surely: up to each
stop the drift is interval integrable and the stopped noise integrand admits the `L²` Itô
integral. Adapted from `WantedExt.Biology.WhiteNoiseTransmissionWanted.IsLocalSolution`,
with a separate Brownian driver per coordinate.

Source: [A. Hening et al., *Stochastic nutrient-plankton models* ((1.3), Theorem 1.1 and
proof, pp. 3, 6)][hening2023plankton]. -/
def Model.IsSolution (p : Model) {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin 3 → ℝ≥0 → Ω → ℝ) (s : Densities)
    (S : ℝ≥0 → Ω → Densities) : Prop :=
  IsProgressive ℱ S ∧ (∀ᵐ ω ∂P, S 0 ω = s ∧ Continuous fun t => S t ω) ∧
  ∃ τ : ℕ → Ω → ℝ≥0,
    (∀ n, IsStoppingTime ℱ (fun ω => (τ n ω : WithTop ℝ≥0))) ∧
    (∀ᵐ ω ∂P, Monotone (fun n => τ n ω) ∧ Tendsto (fun n => τ n ω) atTop atTop) ∧
    ∀ (n : ℕ) (t : ℝ≥0) (i : Fin 3),
      let H := fun (u : ℝ≥0) (ω : Ω) => if u ≤ τ n ω then p.σ i * S u ω i else 0
      IsItoApproximable P ℱ H t ∧ ∀ᵐ ω ∂P,
        let T := min t (τ n ω)
        IntervalIntegrable (fun u : ℝ => p.drift (S u.toNNReal ω) i) volume 0 T ∧
        (S T ω i : ℝ) = (s i : ℝ) + (∫ u in (0 : ℝ)..(T : ℝ), p.drift (S u.toNNReal ω) i) +
          itoIntegral P ℱ (W i) H t ω

/-- `K t s` is the law at time `t` from `s`. Each kernel preserves bounded continuous tests
and gives the conditional law over a time increment given the past, here tested on every
past event and every measurable target set.

Source: [A. Hening et al., *Stochastic nutrient-plankton models* (Theorems 1.1 and 1.4,
pp. 3, 5)][hening2023plankton]. -/
def IsFellerMarkov {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration ℝ≥0 mΩ) (S : Densities → ℝ≥0 → Ω → Densities)
    (K : ℝ≥0 → Kernel Densities Densities) : Prop :=
  (∀ t, IsMarkovKernel (K t)) ∧ (∀ t s, K t s = P.map (S s t)) ∧
    (∀ t (f : Densities →ᵇ ℝ), Continuous fun s => ∫ x, f x ∂K t s) ∧
    ∀ s t u, ∀ A : Set Densities, MeasurableSet A → ∀ B : Set Ω, MeasurableSet[ℱ t] B →
      P (B ∩ (S s (t + u)) ⁻¹' A) = ∫⁻ ω in B, K u (S s t ω) A ∂P

/-- `μ` is the only probability measure concentrated on `A` and invariant under every `K t`.
In particular uniqueness on a face does not rule out equilibria elsewhere.

Source: [A. Hening et al., *Stochastic nutrient-plankton models* (Lemma 2.2, Proposition 1.1,
Theorem 1.4 and §4, proof of Lemma 4.2)][hening2023plankton]. -/
def IsUniqueStationaryOn (K : ℝ≥0 → Kernel Densities Densities) (A : Set Densities)
    (μ : Measure Densities) : Prop :=
  let stationary := fun ν : Measure Densities =>
    IsProbabilityMeasure ν ∧ (∀ᵐ s ∂ν, s ∈ A) ∧ ∀ t, (K t).Invariant ν
  stationary μ ∧ ∀ ν, stationary ν → ν = μ

/-- The invasion rates against a resident law `μ` in the order phytoplankton, zooplankton.
The resource coordinates are `(x,y)` in a single environment. Their respective consumers have
rare per-capita drifts `F₁(x,0)x − α₂` and `F₂(y,0)y − α₃`; independent standard drivers give
identity covariance before scaling by `σ₂, σ₃`. `logGrowth` subtracts half the corresponding
noise variance, and `invasionRate` integrates the result (zero for a nonintegrable function).
The second integrand follows the equation for `log Z` and the boundary average on p. 17.

Source: [A. Hening et al., *Stochastic nutrient-plankton models* (§1.1, p. 4, (2.8) and
proof of Lemma 3.2, p. 17)][hening2023plankton]. -/
def Model.rates (p : Model) (μ : Measure Densities) : Fin 2 → ℝ :=
  let ν : Measure (State 2 1) := μ.map (fun s => (![s 0, s 1], 0))
  let f := fun (i : Fin 2) (r : State 2 1) =>
    ![p.F₁ (r.1 0) 0 * r.1 0 - p.α₂, p.F₂ (r.1 1) 0 * r.1 1 - p.α₃] i
  invasionRate (logGrowth f (fun i _ => p.σ i.succ) 1) ν

/-- **Invasion-rate classification.** On a probability space with a complete right-continuous
filtration, take independent standard Brownian coordinates adapted to it with vector increments
independent of the past. Use the rates of `Model`: positive input and washout, nonnegative
recycling below each loss rate, nondegenerate diagonal noise in the interior, bounded responses
with Lipschitz products `Fᵢ(u,v)u` and nondecreasing `F₁(u,0)u`. From every nonnegative start,
(1.3) has a global nonnegative solution, unique up to indistinguishability for the same drivers.
The family is Feller–Markov. Almost surely nutrient is positive at all positive times and each
initially absent plankton population stays absent.

Represent subsystem laws on their faces by adjoining zero coordinates. On the nutrient axis
the unique stationary probability has inverse-gamma nutrient marginal with shape
`1 + 2α₁/σ₁²` and scale `2Λ/σ₁²`. Its mean uptake less `α₂ + σ₂²/2` gives `λ₁`, equal to
`aΛ/α₁ − α₂ − σ₂²/2` for `F₁ ≡ a`. If `λ₁ > 0`, there is a unique stationary probability
`μ₁₂` on the positive nutrient–phytoplankton face. Its mean of `F₂(y,0)y` less `α₃ + σ₃²/2`
gives `λ₂`. Both uptake integrands are integrable under the respective laws.

For every strictly positive start:
* If `λ₁ < 0`, almost surely `log Y(t)/t → λ₁` and `log Z(t)/t → −α₃ − σ₃²/2`.
* If `λ₁ > 0 > λ₂`, almost surely `log Z(t)/t → λ₂` and the normalized occupation measures of
  `(X,Y)` converge weakly to the first two coordinates of `μ₁₂`, tested against every bounded
  continuous function on the closed quadrant.
* If both rates are positive, there is a unique interior stationary probability and a common
  `q₀ > 1` such that for each `1 ≤ q < q₀` the total variation distance from the transition law
  to that probability times `t^(q−1)` tends to zero.

The Brownian hypotheses follow `WantedExt.Biology.HamiltonJacobiNoiseFilteringWanted`;
the joint almost-sure log-rate limits use the convention of the stochastic food-chain
statements in `WantedExt.Biology.StochasticLotkaVolterraFoodChainWanted`.

Source: [A. Hening et al., *Stochastic nutrient-plankton models* (Assumption 1.1, Theorems
1.1–1.4, Remark 1.2, Proposition 1.1, Lemma 2.2, proof of Lemma 3.2, pp. 17–19, and proof of
Lemma 4.2, (C1))][hening2023plankton]. -/
theorem_wanted invasion_rate_classification (p : Model) {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [hP : IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    [hcomplete : ℱ.IsComplete P] [hright : ℱ.IsRightContinuous] (W : Fin 3 → ℝ≥0 → Ω → ℝ)
    (hW : ∀ i, IsBrownianReal (W i) P) (hadapted : ∀ i, Adapted ℱ (W i))
    (hindep : iIndepFun (fun i ω t => W i t ω) P)
    (hinc : ∀ s t, s ≤ t →
      Indep (ℱ s) (MeasurableSpace.comap (fun ω i => W i t ω - W i s ω) inferInstance) P) :
    ∃ (S : Densities → ℝ≥0 → Ω → Densities) (K : ℝ≥0 → Kernel Densities Densities),
      (∀ s, p.IsSolution P ℱ W s (S s) ∧
        (∀ U, p.IsSolution P ℱ W s U → ∀ᵐ ω ∂P, ∀ t, U t ω = S s t ω) ∧
        ∀ᵐ ω ∂P, ∀ t, (0 < t → 0 < S s t ω 0) ∧
          (s 1 = 0 → S s t ω 1 = 0) ∧ (s 2 = 0 → S s t ω 2 = 0)) ∧
      IsFellerMarkov P ℱ S K ∧
      ∃ μ₁ : Measure Densities,
        IsUniqueStationaryOn K {s | s 1 = 0 ∧ s 2 = 0} μ₁ ∧
        μ₁.map (fun s => (s 0 : ℝ)) =
          invGammaMeasure (1 + 2 * p.α₁ / p.σ 0 ^ 2) (2 * p.Λ / p.σ 0 ^ 2) ∧
        Integrable (fun s => p.F₁ (s 0) 0 * (s 0 : ℝ)) μ₁ ∧
        let rateY := p.rates μ₁ 0
        let interior : Set Densities := {s | ∀ i, 0 < s i}
        (∀ a : ℝ, (∀ u v, p.F₁ u v = a) → rateY = a * p.Λ / p.α₁ - p.α₂ - p.σ 1 ^ 2 / 2) ∧
        (rateY < 0 → ∀ s ∈ interior, ∀ᵐ ω ∂P,
          Tendsto (fun t => Real.log (S s t ω 1) / (t : ℝ)) atTop (𝓝 rateY) ∧
          Tendsto (fun t => Real.log (S s t ω 2) / (t : ℝ)) atTop (𝓝 (-p.α₃ - p.σ 2 ^ 2 / 2))) ∧
        (0 < rateY → ∃ μ₁₂ : Measure Densities,
          IsUniqueStationaryOn K {s | 0 < s 0 ∧ 0 < s 1 ∧ s 2 = 0} μ₁₂ ∧
          Integrable (fun s => p.F₂ (s 1) 0 * (s 1 : ℝ)) μ₁₂ ∧
          let rateZ := p.rates μ₁₂ 1
          (rateZ < 0 → ∀ s ∈ interior, ∀ᵐ ω ∂P,
            Tendsto (fun t => Real.log (S s t ω 2) / (t : ℝ)) atTop (𝓝 rateZ) ∧
            ∀ f : (ℝ≥0 × ℝ≥0) →ᵇ ℝ,
              Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ *
                ∫ u in (0 : ℝ)..(t : ℝ), f (S s u.toNNReal ω 0, S s u.toNNReal ω 1))
                atTop (𝓝 (∫ r, f (r 0, r 1) ∂μ₁₂))) ∧
          (0 < rateZ → ∃ μ : Measure Densities, IsUniqueStationaryOn K interior μ ∧
            ∃ q₀ : ℝ, 1 < q₀ ∧ ∀ s ∈ interior, ∀ q : ℝ, 1 ≤ q → q < q₀ →
              Tendsto (fun t : ℝ≥0 => (t : ℝ) ^ (q - 1) * tvDist (K t s) μ) atTop (𝓝 0)))

end WantedExt.Biology.StochasticNutrientPlankton

end
