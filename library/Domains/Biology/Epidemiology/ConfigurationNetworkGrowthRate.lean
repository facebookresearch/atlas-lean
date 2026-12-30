/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# Infectivity profiles and the growth rate of an SIR epidemic on a configuration network

A large population forms a configuration-model network whose degree law `ν` has finite mean and
variance, so that the early epidemic is locally tree-like. An infected individual draws a random
**infectivity profile** `Λ`, a nonnegative function of the time `t ≥ 0` since infection, and makes
infectious contacts with *each* neighbour at the points of an inhomogeneous Poisson process of
rate `Λ(t)`. Only the first contact along an edge can transmit.

This file fixes the objects of that model that the statements in
`WantedExt.Biology.Epidemiology.ConfigurationNetworkGrowthRateWanted` talk about:

* `totalInfectivity Λ = A = ∫₀^∞ Λ`, and `firstContactRate Λ t = Λ(t) e^{-∫₀^t Λ}`, the rate
  `Λ₁(t)` of the first contact;
* `meanExcessDegree ν = κ = E[D(D-1)] / E[D]`, the mean degree of a node reached along an edge
  less one;
* `reproductionNumber ν μ Λ = κ E[1 - e^{-A}]`, where the profile is random with law `μ` on a
  probability space;
* `infectionIntensity ν μ Λ t = β(t) = κ E[Λ₁(t)]`, `IsGrowthRate ν μ Λ r` (the Lotka–Euler
  equation `∫₀^∞ β(t) e^{-r t} dt = 1`) and `generationIntervalDensity μ Λ`, the density `w₁` of
  the time at which an infection crosses an edge;
* the number `M` of contacts across an edge and their times: given the profile, `M` is Poisson
  with mean `A` and the contact times are i.i.d. with density `Λ / A` on `(0, ∞)`
  (`contactLaw`, `contactTimeLaw`); the time `W₁` of the first contact is the least of them.

## References

* L. Pellis, S. E. F. Spencer, T. House, *Real-time growth rate for general stochastic SIR
  epidemics on unclustered networks*, Mathematical Biosciences 265 (2015), 65–81,
  <https://doi.org/10.1016/j.mbs.2015.04.006>; arXiv:1501.04824 (the locators in the
  documentation of the statements refer to the arXiv version).
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.ConfigurationNetworkGrowthRate

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

/-- The degree law `ν` of a configuration-model network: a probability measure on `ℕ` with finite
second moment (so finite mean and variance) and positive mean degree `E[D]`, so that the network
has edges and `meanExcessDegree ν` is defined. -/
structure IsDegreeLaw (ν : Measure ℕ) : Prop where
  /-- `ν` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure ν
  /-- The degree has finite second moment, hence finite mean and variance. -/
  integrable_sq : Integrable (fun d : ℕ => (d : ℝ) ^ 2) ν
  /-- The mean degree `E[D]` is positive. -/
  meanDegree_pos : 0 < ∫ d : ℕ, (d : ℝ) ∂ν

/-- The mean excess degree `κ = E[D(D-1)] / E[D]` of the degree law `ν`: the mean number of
further neighbours of a node reached along a uniformly chosen edge. -/
noncomputable def meanExcessDegree (ν : Measure ℕ) : ℝ :=
  (∫ d : ℕ, (d : ℝ) * ((d : ℝ) - 1) ∂ν) / ∫ d : ℕ, (d : ℝ) ∂ν

/-- The total infectivity `A = ∫₀^∞ Λ(t) dt` of an infectivity profile `Λ : ℝ → ℝ` (the profile is
only used on `t ≥ 0`). By Lean's convention for the Bochner integral this is `0` for a profile
that is not integrable on `(0, ∞)`. -/
noncomputable def totalInfectivity (Λ : ℝ → ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), Λ t

/-- The rate `Λ₁(t) = Λ(t) e^{-∫₀^t Λ(s) ds}` at which the first infectious contact across an
edge occurs, for an infectivity profile `Λ`. -/
noncomputable def firstContactRate (Λ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Λ t * exp (-∫ s in (0 : ℝ)..t, Λ s)

/-- A random infectivity profile: `Λ ω t` is the infectivity at time `t ≥ 0` since infection of
the individual `ω`, drawn from the probability measure `μ`. The profile is jointly measurable in
`(ω, t)`, nonnegative on `t ≥ 0`, integrable on `(0, ∞)` for almost every `ω`, and has finite
mean total infectivity `E[A] < ∞`. -/
structure IsInfectivityProfile {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Λ : Ω → ℝ → ℝ) : Prop where
  /-- `μ` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- The profile is jointly measurable in the individual and the time. -/
  measurable : Measurable fun p : Ω × ℝ => Λ p.1 p.2
  /-- The infectivity is nonnegative at every time `t ≥ 0`. -/
  nonneg : ∀ ω, ∀ t : ℝ, 0 ≤ t → 0 ≤ Λ ω t
  /-- Almost every profile has finite total infectivity. -/
  integrableOn : ∀ᵐ ω ∂μ, IntegrableOn (Λ ω) (Ioi 0)
  /-- The mean total infectivity `E[A]` is finite. -/
  integrable_total : Integrable (fun ω => totalInfectivity (Λ ω)) μ

/-- The basic reproduction number `R₀ = κ E[1 - e^{-A}]` of the epidemic with degree law `ν` and
random infectivity profile `Λ` with law `μ`, where `κ = meanExcessDegree ν` and
`A = totalInfectivity (Λ ω)`. -/
noncomputable def reproductionNumber {Ω : Type*} [MeasurableSpace Ω] (ν : Measure ℕ)
    (μ : Measure Ω) (Λ : Ω → ℝ → ℝ) : ℝ :=
  meanExcessDegree ν * ∫ ω, (1 - exp (-totalInfectivity (Λ ω))) ∂μ

/-- The mean infection intensity `β(t) = κ E[Λ₁(t)]` of a typical early infective, `t` units of
time after its infection, where `Λ₁` is `firstContactRate`. -/
noncomputable def infectionIntensity {Ω : Type*} [MeasurableSpace Ω] (ν : Measure ℕ)
    (μ : Measure Ω) (Λ : Ω → ℝ → ℝ) (t : ℝ) : ℝ :=
  meanExcessDegree ν * ∫ ω, firstContactRate (Λ ω) t ∂μ

/-- `r` solves the **Lotka–Euler equation** `∫₀^∞ β(t) e^{-r t} dt = 1` of the epidemic, with `β`
the mean infection intensity `infectionIntensity`. Since the integral of a non-integrable
function is `0` in Lean, the equation also says that `t ↦ β(t) e^{-r t}` is integrable on
`(0, ∞)`. -/
def IsGrowthRate {Ω : Type*} [MeasurableSpace Ω] (ν : Measure ℕ) (μ : Measure Ω)
    (Λ : Ω → ℝ → ℝ) (r : ℝ) : Prop :=
  ∫ t in Ioi (0 : ℝ), infectionIntensity ν μ Λ t * exp (-r * t) = 1

/-- **The Lotka–Euler equation from the renewal equation.** For every degree law `ν`, profile law
`μ`, profile `Λ` and real `r`, the exponential `i(τ) = e^{r τ}` solves the renewal equation
`i(τ) = ∫₀^∞ β(t) i(τ - t) dt` of the expected incidence for every `τ` if and only if `r` solves the
Lotka–Euler equation `∫₀^∞ β(t) e^{-r t} dt = 1` (`IsGrowthRate`). By Lean's convention for the
Bochner integral, a non-integrable integrand gives `0` on the left, so then neither side holds.
This is the instance, for the density `β`, of
`MathlibExt.Biology.Epidemiology.EulerLotka.renewal_exp_iff`.

Source: Pellis–Spencer–House (2015), Section 2.4 (arXiv version), Eqs. (8)–(9). -/
theorem exp_solves_renewal_iff {Ω : Type*} [MeasurableSpace Ω] (ν : Measure ℕ) (μ : Measure Ω)
    (Λ : Ω → ℝ → ℝ) (r : ℝ) :
    (∀ τ : ℝ, exp (r * τ) =
        ∫ t in Ioi (0 : ℝ), infectionIntensity ν μ Λ t * exp (r * (τ - t))) ↔
      IsGrowthRate ν μ Λ r := by
  have key : ∀ τ : ℝ, ∫ t in Ioi (0 : ℝ), infectionIntensity ν μ Λ t * exp (r * (τ - t)) =
      exp (r * τ) * ∫ t in Ioi (0 : ℝ), infectionIntensity ν μ Λ t * exp (-r * t) := by
    intro τ
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only
    rw [show r * (τ - t) = r * τ + -r * t by ring, exp_add]
    ring
  simp_rw [key]
  unfold IsGrowthRate
  constructor
  · intro h
    have h0 := h 0
    simpa using h0.symm
  · intro h τ
    rw [h, mul_one]

/-- The generation-interval density `w₁(t) = E[Λ₁(t)] / E[1 - e^{-A}]`: the density of the time
since infection at which an infection crosses an edge, given that it does. -/
noncomputable def generationIntervalDensity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Λ : Ω → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ ω, firstContactRate (Λ ω) t ∂μ) / ∫ ω, (1 - exp (-totalInfectivity (Λ ω))) ∂μ

/-- The law of the time of a single infectious contact across an edge, given the infectivity
profile `Λ`: the measure on `(0, ∞)` with density `Λ(t) / A`, `A = totalInfectivity Λ`. It is a
probability measure exactly when `0 < A < ∞`. -/
noncomputable def contactTimeLaw (Λ : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun t => ENNReal.ofReal (Λ t / totalInfectivity Λ)

/-- The joint law, given the infectivity profile `Λ`, of the number `M` of infectious contacts
across an edge and the sequence `T 0, T 1, …` of contact times: `M` is Poisson with mean
`A = totalInfectivity Λ` and, independently of `M`, the `T i` are i.i.d. with law
`contactTimeLaw Λ`. Only `T i` with `i < M` are contacts. It is a probability measure for every
profile. When `A ≤ 0` there is no infectivity: `M = 0` and the `T i` are set to `0`, and the
contact times are never used. -/
noncomputable def contactLaw (Λ : ℝ → ℝ) : Measure (ℕ × (ℕ → ℝ)) :=
  (poissonMeasure (totalInfectivity Λ).toNNReal).prod
    (Measure.infinitePi fun _ : ℕ =>
      if 0 < totalInfectivity Λ then contactTimeLaw Λ else Measure.dirac 0)

/-- The probability `P(M = m)` that exactly `m` infectious contacts occur across an edge,
averaged over the random profile: `E_Λ[P(M = m | Λ)]`. -/
noncomputable def probContacts {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Λ : Ω → ℝ → ℝ)
    (m : ℕ) : ℝ :=
  ∫ ω, (contactLaw (Λ ω)).real {q | q.1 = m} ∂μ

/-- The probability `P(M > 0)` that at least one infectious contact occurs across an edge,
averaged over the random profile. -/
noncomputable def probContact {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Λ : Ω → ℝ → ℝ) : ℝ :=
  ∫ ω, (contactLaw (Λ ω)).real {q | 0 < q.1} ∂μ

/-- The probability `P(M > 0, W₁ ≤ x)` that at least one infectious contact occurs across an edge
and the first of them is made by time `x`, averaged over the random profile: `W₁` is the least
`T i` with `i < M`. -/
noncomputable def probFirstContactLE {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Λ : Ω → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ω, (contactLaw (Λ ω)).real {q | 0 < q.1 ∧ ∃ i < q.1, q.2 i ≤ x} ∂μ

end Domains.Biology.Epidemiology.ConfigurationNetworkGrowthRate
