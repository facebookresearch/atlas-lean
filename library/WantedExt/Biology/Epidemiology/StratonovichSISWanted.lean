/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.StratonovichSISSpectrum
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Data.EReal.Operations

/-! # Analytic transition-law targets of the demographic Stratonovich SIS model

The laws concern the interior process and its explicit solution. A boundary law at
zero is not excluded by uniqueness on the open state space. Extinction is stated
under the strict inequality on the graph page, not at the unsupported equality case.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, Theorems 1–3.
-/

@[expose] public section

open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Domains.Biology.Epidemiology.StratonovichSIS

/-- The transformed Stratonovich solution in its integrating-factor formulation.
After division by the path growth factor, the equation is an ordinary time integral.
The candidate is continuous and positive on the nonnegative time axis.

Derived here by removing the linear Stratonovich noise in scaled odds.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, (2.8)–(2.10) and (3.5)–(3.6). -/
def IsTransformedPathSolution (p : Params) (x₀ : ℝ) (w x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Ici 0) ∧ (∀ t ≥ 0, 0 < x t) ∧
    ∀ t ≥ 0, x t / pathGrowth p w t = x₀ - p.sigma ^ 2 / 2 *
      ∫ u in (0 : ℝ)..t, x u ^ 2 / pathGrowth p w u

/-- For positive initial odds and a continuous driving path, the explicit formula
is the unique positive solution of the transformed integrating-factor equation on
`[0,∞)`. For Brownian driving paths this is the representation of the Stratonovich
solution in the source, not a classical derivative of Brownian motion.

Derived here by stating uniqueness in integrating-factor coordinates.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, equations (2.4)–(2.10), (3.5). -/
theorem_wanted transformedPath_exists_unique (p : Params) {x₀ : ℝ} (hx₀ : 0 < x₀)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Ici 0)) :
    IsTransformedPathSolution p x₀ w (transformedPath p x₀ w) ∧
    ∀ x, IsTransformedPathSolution p x₀ w x → EqOn x (transformedPath p x₀ w) (Ici 0)

/-- The one-time transition law of the explicit transformed solution started at `x₀`.
The Brownian process is indexed by nonnegative reals, and the time integrals in the
formula use its extension by the value at time zero for negative times.

Derived here by pushing the driving law forward along the solution map.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, (2.8) and Theorem 2. -/
noncomputable def transformedTransitionLaw {Ω : Type*} [MeasurableSpace Ω]
    (p : Params) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (x₀ t : ℝ) : Measure ℝ :=
  Measure.map (fun ω => transformedPath p x₀ (fun u => W u.toNNReal ω) t) P

/-- A probability measure is stationary for the transformed model on `(0,∞)` if
it is concentrated there and each time marginal equals the initial law when the
initial scaled odds are independent of the Brownian driver.

Derived here using a product measure for the independent initial draw.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, (2.4) and Theorem 2. -/
def IsTransformedStationaryLaw {Ω : Type*} [MeasurableSpace Ω] (p : Params)
    (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ ν (Ioi (0 : ℝ)) = 1 ∧
    ∀ t ≥ 0, Measure.map (fun z : ℝ × Ω =>
      transformedPath p z.1 (fun u => W u.toNNReal z.2) t) (ν.prod P) = ν

/-- The unique stationary probability law on positive scaled odds is the unit-rate
Gamma law with shape `Ā+1`, when that shape and the noise amplitude are positive.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, Theorem 2 and (3.10)–(3.11). -/
theorem_wanted transformed_stationary_iff_gamma {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (p : Params) (hs : 0 < p.sigma) (ha : 0 < abar p + 1) (ν : Measure ℝ) :
    IsTransformedStationaryLaw p P W ν ↔ ν = gammaMeasure (abar p + 1) 1

/-- For positive removal, positive noise, interior `I₀` and `R₀ < 1`, the almost-sure upper
exponential growth rate of the infected count is at most `β−μ−γ`, which is negative. The limsup is
taken in the extended reals.

Derived here: we retain the strict inequality on `R₀`. The printed proof does not
establish a negative upper bound at equality. The log-noise coefficient is the
original amplitude divided by the infected count, not the original amplitude itself.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, Theorem 1 and (2.8)–(2.10). -/
theorem_wanted infected_limsup_log_rate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (p : Params) {I₀ : ℝ} (hI : I₀ ∈ Ioo 0 p.population) (hs : 0 < p.sigma)
    (hr : 0 < removal p) (hR : reproductionNumber p < 1) :
    ∀ᵐ ω ∂P, Filter.limsup (fun t : ℝ≥0 =>
      ((Real.log (fromScaledOdds p (transformedPath p (scaledOdds p I₀)
        (fun u => W u.toNNReal ω) (t : ℝ))) / (t : ℝ) : ℝ) : EReal)) atTop ≤
      ((p.beta - removal p : ℝ) : EReal)

/-- The backward Laguerre mode solves the eigenfunction equation at the matching
finite-spectrum decay rate, for every index in the strict source range.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, Theorem 2 and (3.12)–(3.18). -/
theorem_wanted discreteMode_eigenfunction (p : Params) (hs : 0 < p.sigma) {n : ℕ}
    (hn : n ∈ discreteIndices p) :
    let h := fun x : ℝ => x ^ (-(n : ℝ)) * laguerreValue n (modeAlpha p n) x
    ∀ x > 0, backwardGenerator p h x = -discreteRate p n * h x

/-- The normalized Whittaker mode solves the backward eigenfunction equation at the
matching continuous-spectrum decay rate for `η > 0`.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, Theorem 2 and (3.13)–(3.18). -/
theorem_wanted continuousMode_eigenfunction (p : Params) (hs : 0 < p.sigma)
    (ha : 0 < abar p + 1) {eta : ℝ} (hη : 0 < eta) (w : ℝ → ℝ → ℝ)
    (hw : IsSpectralWhittaker p eta (w eta)) :
    ∀ x > 0, backwardGenerator p (continuousMode p w eta) x =
      -continuousRate p eta * continuousMode p w eta x

/-- For a Brownian driver and `σ > 0`, the transformed transition law has the explicit
Laguerre–Whittaker density for positive times and positive initial odds when `Ā+1>0`. The
continuous modes are the normalized Whittaker solutions and the integral converges on the positive
spectral axis. At every positive state the density tends to the stationary gamma density.

Derived here: the law is stated with a restricted Lebesgue density and the pointwise
limit uses the same mode family as the transition formula.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, Theorem 2,
Theorem 3, and equation (3.34). -/
theorem_wanted transformedTransitionLaw_spectral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (p : Params) (hs : 0 < p.sigma) (ha : 0 < abar p + 1) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ w : ℝ → ℝ → ℝ, (∀ eta > 0, IsSpectralWhittaker p eta (w eta)) ∧
      (∀ t > 0, (∀ x > 0, 0 ≤ transformedSpectralDensity p w t x₀ x ∧
        IntegrableOn (fun eta => Real.exp (-continuousRate p eta * t) *
          continuousMode p w eta x₀ * continuousMode p w eta x) (Ioi 0)) ∧
        transformedTransitionLaw p P W x₀ t =
          (volume.restrict (Ioi (0 : ℝ))).withDensity
            (fun x => ENNReal.ofReal (transformedSpectralDensity p w t x₀ x))) ∧
      ∀ x > 0, Tendsto (fun t => transformedSpectralDensity p w t x₀ x) atTop
        (𝓝 (gammaPDFReal (abar p + 1) 1 x))

/-- For `N > 0`, `μ+γ > 0`, `σ > 0` and `Ā+1 > 0`, the stationary infected-count law is the
inverse-odds pushforward of the gamma law. It has the density in (3.30), and the CDF at an interior
point is the lower incomplete Gamma integral divided by `Γ(Ā+1)`.

Derived here: the lower incomplete Gamma function in (3.35) is expressed by its defining
integral rather than a separate special-function constant.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, Theorem 3 and (3.35). -/
theorem_wanted infected_stationary_change_of_variables (p : Params)
    (hN : 0 < p.population) (hs : 0 < p.sigma) (hr : 0 < removal p) (ha : 0 < abar p + 1) :
    let ν := Measure.map (fromScaledOdds p) (gammaMeasure (abar p + 1) 1)
    ν = (volume.restrict (Ioo 0 p.population)).withDensity
      (fun I => ENNReal.ofReal (infectedStationaryDensity p I)) ∧
    ∀ I ∈ Ioo 0 p.population, cdf ν I =
      (∫ u in (0 : ℝ)..scaledOdds p I, u ^ abar p * Real.exp (-u)) / Real.Gamma (abar p + 1)

/-- For `N > 0`, `μ+γ > 0` and `σ > 0`, a density of the transformed transition law supported on the
positive half-line pushes forward to the infected-count density by the scaled-odds Jacobian. The
susceptible-count density is its reflection about half the population size.

Derived here as a measure form of the two change-of-variable formulas in (3.30).

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, Theorem 3, (3.30)–(3.33). -/
theorem_wanted countTransition_change_of_variables (p : Params) (hN : 0 < p.population)
    (hs : 0 < p.sigma) (hr : 0 < removal p) (f : ℝ → ℝ) (hf : Measurable f) :
    let ν := (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x => ENNReal.ofReal (f x))
    Measure.map (fromScaledOdds p) ν =
      (volume.restrict (Ioo 0 p.population)).withDensity
        (fun I => ENNReal.ofReal (oddsJacobian p I * f (scaledOdds p I))) ∧
    Measure.map (fun x => p.population - fromScaledOdds p x) ν =
      (volume.restrict (Ioo 0 p.population)).withDensity (fun S =>
        ENNReal.ofReal (oddsJacobian p (p.population - S) * f (scaledOdds p (p.population - S))))

end Domains.Biology.Epidemiology.StratonovichSIS
