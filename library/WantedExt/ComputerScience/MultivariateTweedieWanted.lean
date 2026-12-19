/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Generative.ScoreDiffusion
public import MathlibExt.Probability.Distributions.GaussianDensity
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! # Multivariate Tweedie formula for general priors -/

namespace WantedExt.ComputerScience

open Cslib.MachineLearning.ScoreDiffusion (logDensityScore)
open MetaMathlibExt (multivariateGaussianPDFReal)
open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "Cov" => Matrix (Fin d) (Fin d) ℝ

/-- **Multivariate Tweedie formula for general priors.** Let `q₀` be a Borel probability law on
`ℝᵈ` with finite first moment, with `d ≥ 1`, and let `σ > 0`. Take `X ∼ q₀` and an independent
centered Gaussian `Z` of covariance `Σ`, and observe `Y = X + σ Z`. For positive definite `Σ`,
the marginal density `q(y)` of `Y` is the integral of the Gaussian density of mean `x` and
covariance `σ² Σ` against `q₀(dx)`. It is strictly positive and smooth. Both the scalar marginal
integrand and the vector numerator integrand are integrable for every `y`.

The canonical Bayes posterior mean at `y` is the integral of `x` weighted by the same Gaussian
density, divided by `q(y)`. It represents the conditional expectation almost everywhere after
composition with `Y`. For every `y`, the Bayes mean equals `y + σ² Σ ∇ log q(y)`, with
`logDensityScore` as the spatial score. For standard Gaussian noise (`Σ = I`), the formula
reads `y + σ² ∇ log q(y)`. The everywhere claim concerns the displayed Bayes version, not an
arbitrary representative of conditional expectation.

The hypothesis `_hd` records the page's positive dimension; the formula also makes sense in
dimension zero, where the vector space consists of a single point.

Source: M. Raphan and E. P. Simoncelli, *Least squares estimation without priors or supervision*,
Neural Computation 23(2) (2011), 374–420, §2.1, Eq. (2.4) for the scalar formula, and §6.1.2,
Eq. (6.6) and Table 1 for the vector formula with general Gaussian covariance, reporting the
classical Miyasawa identity. <https://doi.org/10.1162/NECO_a_00076>.
The source does not prove the full statement here for arbitrary Borel priors, including those
without a density, with an everywhere smooth positive marginal, pointwise integrability and
the explicit almost-everywhere identification with conditional expectation. -/
public theorem_wanted multivariateTweedie (_hd : 0 < d) (σ : ℝ) (hσ : 0 < σ)
    (q₀ : Measure V) [IsProbabilityMeasure q₀] (hfirst : Integrable (fun x : V => x) q₀) :
    let likelihood (C : Cov) (x y : V) : ℝ := multivariateGaussianPDFReal x (σ ^ 2 • C) y
    let marginal (C : Cov) (y : V) : ℝ := ∫ x, likelihood C x y ∂q₀
    let joint (C : Cov) : Measure (V × V) := q₀.prod (multivariateGaussian (0 : V) C)
    let observe (xz : V × V) : V := xz.1 + σ • xz.2
    let posteriorMean (C : Cov) (y : V) : V :=
      (marginal C y)⁻¹ • ∫ x, likelihood C x y • x ∂q₀
    let isBayesVersion (C : Cov) : Prop :=
      ContDiff ℝ ∞ (marginal C) ∧
      (joint C).map observe =
        (volume : Measure V).withDensity (fun y => ENNReal.ofReal (marginal C y)) ∧
      (∀ y, 0 < marginal C y ∧ Integrable (fun x => likelihood C x y) q₀ ∧
        Integrable (fun x => likelihood C x y • x) q₀) ∧
      MeasureTheory.condExp (MeasurableSpace.comap observe inferInstance)
        (joint C) (Prod.fst : V × V → V) =ᵐ[joint C] (posteriorMean C ∘ observe)
    (isBayesVersion 1 ∧
      ∀ y, posteriorMean 1 y = y + σ ^ 2 • logDensityScore (marginal 1) y) ∧
    ∀ C : Cov, C.PosDef → isBayesVersion C ∧
      ∀ y, posteriorMean C y = y + σ ^ 2 • Matrix.toEuclideanLin C (logDensityScore (marginal C) y)

end WantedExt.ComputerScience
