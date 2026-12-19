/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Distributions.Gaussian.Basic

/-!
# Sparse deconvolution of pulsatile cortisol

The sparse deconvolution model of a sampled 24-hour serum cortisol series: a two-compartment model
driven by nonnegative impulse amounts on a 1440-minute grid and observed every 10 minutes, 144
times, with additive Gaussian noise; its least-squares problem with 15 to 22 secretory events;
the power-norm relaxation; the ideal coordinate-descent steps; the admissible outputs of the
reweighted-norm input update with a support cap; and the selection of the regularization weight.

`sparse_deconvolution` constructs `DeconvolutionSpecification noiseLaw`: each field is the
right-hand side of its defining equation (derived here).

The declarations keep the names, statements and docstrings with which they were stated in
`WantedExt`. The Gaussian hypothesis `hGaussian` of `sparse_deconvolution`, the source's noise
model, stays in its signature as the wanted states it and is intentionally unused: every
defining equation holds for every noise law. The unused-variable linter is turned off for that
one declaration only.

## References

* [R. T. Faghih, M. A. Dahleh, G. K. Adler, E. B. Klerman and E. N. Brown, *Deconvolution of
  Serum Cortisol Levels by Using Compressed Sensing* (Methods, "Model Formulation", Eqs. (1)–(5),
  p. 3; "Estimation", problem (6), pp. 3 and 5, relaxation (7) and coordinate-descent steps
  (8)–(9), p. 5, the FOCUSS+ update with at most 22 nonzero entries, p. 5, and generalized
  cross-validation, Eqs. (10)–(11), p. 7)][faghih2014deconvolution]: the input–output model with
  Gaussian measurement noise, the sparse problem under `15 ≤ ‖u‖₀ ≤ 22`, `u ≥ 0`, `4 θ₂ ≤ θ₁`
  and `θ ≥ 0`, its relaxation and the estimation steps. The strict inequality `θ₂ < θ₁`, under
  which the impulse kernel's denominator `θ₁ - θ₂` is nonzero, is this formalization's
  restriction, not the source's.
-/

@[expose] public section

namespace WantedExt.Biology.SparseCortisolDeconvolutionWanted

open MeasureTheory ProbabilityTheory

abbrev Input := Fin 1440 → ℝ
abbrev Observations := Fin 144 → ℝ

/-- A pair `(θ₁, θ₂)` of real numbers: the infusion rate of cortisol from the adrenal glands
into the blood first, and the clearance rate of cortisol by the liver second. -/
abbrev Rates := ℝ × ℝ

def measurementMinute (r : Fin 144) : ℕ := 10 * (r.val + 1)

noncomputable def kernel (θ : Rates) (s : ℝ) : ℝ :=
  θ.1 / (θ.1 - θ.2) * (Real.exp (-θ.2 * s) - Real.exp (-θ.1 * s))

noncomputable def initialResponse (θ : Rates) : Observations :=
  fun r => Real.exp (-θ.2 * (measurementMinute r : ℝ))

/-- The `144 × 1440` input-response matrix for rates `θ = (θ₁, θ₂)`: its entry in row `r` and
column `j` is `κ(10*(r+1) - j)` when `j < 10*(r+1)` and `0` otherwise, where
`κ(s) = θ₁ / (θ₁ - θ₂) * (exp(-θ₂*s) - exp(-θ₁*s))`, with `x / 0 = 0`, so the matrix is zero
when `θ₁ = θ₂`. Input index `j` denotes `q_{j+1}`; row `r` is sampled at minute `10*(r+1)`. -/
noncomputable def inputResponse (θ : Rates) : Matrix (Fin 144) (Fin 1440) ℝ :=
  fun r j => if j.val < measurementMinute r then
    kernel θ ((measurementMinute r : ℝ) - (j.val : ℝ)) else 0

noncomputable def meanSeries (θ : Rates) (y₀ : ℝ) (u : Input) : Observations :=
  fun r => initialResponse θ r * y₀ + Matrix.mulVec (inputResponse θ) u r

noncomputable def supportCount (u : Input) : ℕ := by
  classical
  exact (Function.support u).toFinset.card

def nonnegativeInputs : Set Input := {u | ∀ j, 0 ≤ u j}

def feasibleRates : Set Rates :=
  {θ | 0 ≤ θ.2 ∧ θ.2 < θ.1 ∧ 4 * θ.2 ≤ θ.1}

def relaxedDomain : Set (Rates × Input) :=
  {x | x.1 ∈ feasibleRates ∧ x.2 ∈ nonnegativeInputs}

noncomputable def sparseDomain : Set (Rates × Input) :=
  {x | x ∈ relaxedDomain ∧ 15 ≤ supportCount x.2 ∧ supportCount x.2 ≤ 22}

noncomputable def squaredResidual (y : Observations) (y₀ : ℝ)
    (θ : Rates) (u : Input) : ℝ :=
  ∑ r : Fin 144, (y r - meanSeries θ y₀ u r) ^ 2

noncomputable def objective (y : Observations) (y₀ lam p : ℝ)
    (θ : Rates) (u : Input) : ℝ :=
  squaredResidual y y₀ θ u / 2 + lam * ∑ j : Fin 1440, Real.rpow |u j| p

/-- Rate and input sequences `θ` and `u` follow the ideal coordinate-descent steps for
`J(η, v) = (1/2) * ∑ r, (y r - (Aη*y₀ + Bη*v) r)^2 + lam * ∑ j, |v j|^p`, with `Aη*y₀ + Bη*v`
the mean series of `initialResponse` and `inputResponse`: `θ 0` is feasible
(`θ₁ > θ₂ ≥ 0` and `4*θ₂ ≤ θ₁`), `u 0` is nonnegative, and for every `l`, `u (l+1)` minimizes
`J(θ l, ·)` over nonnegative inputs and `θ (l+1)` minimizes `J(·, u (l+1))` over feasible rates.
No assertion is made that such sequences exist. -/
noncomputable def idealIterates (y : Observations) (y₀ lam p : ℝ)
    (θ : ℕ → Rates) (u : ℕ → Input) : Prop :=
  θ 0 ∈ feasibleRates ∧ u 0 ∈ nonnegativeInputs ∧
    ∀ l : ℕ,
      u (l + 1) ∈ nonnegativeInputs ∧
      IsMinOn (objective y y₀ lam p (θ l)) nonnegativeInputs (u (l + 1)) ∧
      θ (l + 1) ∈ feasibleRates ∧
      IsMinOn (fun η => objective y y₀ lam p η (u (l + 1)))
        feasibleRates (θ (l + 1))

/-- For a fitted-input path `fit`, giving an input for each weight, the regularization weights
`λ > 0` for which `fit λ` is nonnegative and has at least 15 and at most 22 nonzero entries. -/
noncomputable def sparsityWeights (fit : ℝ → Input) : Set ℝ :=
  {lam | 0 < lam ∧ fit lam ∈ nonnegativeInputs ∧
    15 ≤ supportCount (fit lam) ∧ supportCount (fit lam) ≤ 22}

/-- The data of the sparse cortisol deconvolution model for a noise law `noiseLaw` on the 144
observations, each field fixed by its equation. Write `Aθ*y₀ + Bθ*u` for the mean series of
`initialResponse` and `inputResponse`, call rates feasible when `θ₁ > θ₂ ≥ 0` and `4*θ₂ ≤ θ₁`,
and let `J(θ, u) = (1/2) * ∑ r, (y r - (Aθ*y₀ + Bθ*u) r)^2 + lam * ∑ j, |u j|^p`.
* `observationLaw θ y₀ u`, for `θ₁ > θ₂ ≥ 0` and a nonnegative input `u`, is the law of
  `Aθ*y₀ + Bθ*u + v` for `v` drawn from `noiseLaw`.
* `sparseInfimum y y₀` is the infimum of `∑ r, (y r - (Aθ*y₀ + Bθ*u) r)^2` over feasible rates
  and nonnegative inputs with at least 15 and at most 22 nonzero entries.
* For `lam > 0` and `0 < p ≤ 2`, `relaxedSolutions y y₀ lam p` is the set of minimizers of `J`
  over feasible rates and nonnegative inputs, and `coordinateIterations y y₀ lam p` is the set
  of sequence pairs satisfying `idealIterates y y₀ lam p`.
* `cappedInputOutputs cap` is the set of nonnegative inputs with at most `cap` nonzero entries,
  the admissible outputs of the source's FOCUSS-type reweighted-norm update, not identified
  with the ideal input minimizer.
* `selectableWeights fit` is `sparsityWeights fit`, and `gcvChoices fit gcvScore` is the set of
  weights in `sparsityWeights fit` at which the supplied score `gcvScore` is least on that set;
  no score formula or existence of a least weight is imposed. -/
structure DeconvolutionSpecification (noiseLaw : Measure Observations) where
  observationLaw : Rates → ℝ → Input → Measure Observations
  observationLaw_eq : ∀ (θ : Rates) (y₀ : ℝ) (u : Input),
    0 ≤ θ.2 → θ.2 < θ.1 → u ∈ nonnegativeInputs →
      observationLaw θ y₀ u = noiseLaw.map (fun v => meanSeries θ y₀ u + v)
  sparseInfimum : Observations → ℝ → ℝ
  sparseInfimum_eq : ∀ (y : Observations) (y₀ : ℝ),
    sparseInfimum y y₀ =
      sInf ((fun x : Rates × Input => squaredResidual y y₀ x.1 x.2) '' sparseDomain)
  relaxedSolutions : Observations → ℝ → ℝ → ℝ → Set (Rates × Input)
  relaxedSolutions_eq : ∀ (y : Observations) (y₀ lam p : ℝ),
    0 < lam → 0 < p → p ≤ 2 →
      relaxedSolutions y y₀ lam p = {x | x ∈ relaxedDomain ∧
        IsMinOn (fun z : Rates × Input => objective y y₀ lam p z.1 z.2) relaxedDomain x}
  coordinateIterations : Observations → ℝ → ℝ → ℝ →
    Set ((ℕ → Rates) × (ℕ → Input))
  coordinateIterations_eq : ∀ (y : Observations) (y₀ lam p : ℝ),
    0 < lam → 0 < p → p ≤ 2 →
      coordinateIterations y y₀ lam p = {x | idealIterates y y₀ lam p x.1 x.2}
  cappedInputOutputs : ℕ → Set Input
  cappedInputOutputs_eq : ∀ cap : ℕ,
    cappedInputOutputs cap = {u | u ∈ nonnegativeInputs ∧ supportCount u ≤ cap}
  selectableWeights : (ℝ → Input) → Set ℝ
  selectableWeights_eq : ∀ fit : ℝ → Input, selectableWeights fit = sparsityWeights fit
  gcvChoices : (ℝ → Input) → (ℝ → ℝ) → Set ℝ
  gcvChoices_eq : ∀ (fit : ℝ → Input) (gcvScore : ℝ → ℝ),
    gcvChoices fit gcvScore = {lam | lam ∈ sparsityWeights fit ∧
      IsMinOn gcvScore (sparsityWeights fit) lam}

set_option linter.unusedVariables false in
/-- Sparse deconvolution of pulsatile cortisol on a 1440-minute, 24-hour input grid, with
144 observations at minutes 10,20,...,1440 and Gaussian measurement noise. The observation law
is `y = Aθ*y₀ + Bθ*u + v`, with the exponential initial response and the two-compartment impulse
kernel in `initialResponse` and `inputResponse`. Input amounts are nonnegative; rates obey
`θ₁ > θ₂ ≥ 0` and `4*θ₂ ≤ θ₁`, including zero clearance.

The sparse problem is the infimum of the sum of squared residuals over inputs having 15–22
nonzeros. For `λ > 0` and `0 < p ≤ 2`, its relaxation minimizes half that sum plus
`λ * ∑ j, |u j|^p` over nonnegative inputs and feasible rates, without a hard support constraint.
The ideal coordinate updates minimize first over inputs and then over rates. Their solution
sets and iteration relation may be empty: neither attainment nor convergence is asserted.

The source uses a FOCUSS-type reweighted-norm input update with a prescribed support cap;
only its admissible output domain is specified here, with no global-optimality assertion.
For a supplied fitted-input path, select positive weights yielding 15–22 nonzeros, then tune
by minimizing a supplied generalized cross-validation score over those weights. The numerical
update and score formula are not specified by this definition. The Gaussian law has no imposed
mean, covariance, or independence condition.

Source: R. T. Faghih, M. A. Dahleh, G. K. Adler, E. B. Klerman and E. N. Brown,
"Deconvolution of Serum Cortisol Levels by Using Compressed Sensing", PLoS ONE 9(1) (2014),
e85204, Methods, "Model formulation", Equations (1)–(5), and "Estimation", problems (6)–(7),
coordinate steps (8)–(9), the FOCUSS variant and regularization selection,
https://doi.org/10.1371/journal.pone.0085204. -/
noncomputable def sparse_deconvolution (noiseLaw : Measure Observations)
    (hGaussian : IsGaussian noiseLaw) : DeconvolutionSpecification noiseLaw where
  -- Each field is the right-hand side of its defining equation.
  observationLaw θ y₀ u := noiseLaw.map (fun v => meanSeries θ y₀ u + v)
  observationLaw_eq _ _ _ _ _ _ := rfl
  sparseInfimum y y₀ :=
    sInf ((fun x : Rates × Input => squaredResidual y y₀ x.1 x.2) '' sparseDomain)
  sparseInfimum_eq _ _ := rfl
  relaxedSolutions y y₀ lam p := {x | x ∈ relaxedDomain ∧
    IsMinOn (fun z : Rates × Input => objective y y₀ lam p z.1 z.2) relaxedDomain x}
  relaxedSolutions_eq _ _ _ _ _ _ _ := rfl
  coordinateIterations y y₀ lam p := {x | idealIterates y y₀ lam p x.1 x.2}
  coordinateIterations_eq _ _ _ _ _ _ _ := rfl
  cappedInputOutputs cap := {u | u ∈ nonnegativeInputs ∧ supportCount u ≤ cap}
  cappedInputOutputs_eq _ := rfl
  selectableWeights fit := sparsityWeights fit
  selectableWeights_eq _ := rfl
  gcvChoices fit gcvScore := {lam | lam ∈ sparsityWeights fit ∧
    IsMinOn gcvScore (sparsityWeights fit) lam}
  gcvChoices_eq _ _ := rfl

end WantedExt.Biology.SparseCortisolDeconvolutionWanted
