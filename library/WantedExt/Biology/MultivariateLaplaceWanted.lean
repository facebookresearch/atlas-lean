/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

open MeasureTheory ProbabilityTheory Matrix WithLp

@[expose] public section

noncomputable def multivariateLaplacePDFReal (T : ℕ) (S : Matrix (Fin T) (Fin T) ℝ)
    (β : EuclideanSpace ℝ (Fin T)) : ℝ :=
  (((T : ℝ) * Real.Gamma ((T : ℝ) / 2)) /
    (Real.sqrt S.det * Real.pi ^ ((T : ℝ) / 2) * Real.Gamma (1 + (T : ℝ)) * (2 : ℝ) ^ (1 + T))) *
    Real.exp (-(Real.sqrt (ofLp β ⬝ᵥ S⁻¹ *ᵥ ofLp β)) / 2)

noncomputable def multivariateLaplacePrior (T : ℕ) (S : Matrix (Fin T) (Fin T) ℝ) :
    Measure (EuclideanSpace ℝ (Fin T)) :=
  (ProbabilityTheory.gammaMeasure (((T : ℝ) + 1) / 2) (1 / 8)).bind
    (fun v => ProbabilityTheory.multivariateGaussian 0 (v • S))

/-- **Multivariate Laplace prior as a normal scale mixture.** Let `T ≥ 1` and `S` be a `T × T`
positive definite scale matrix with zero-mean multivariate Laplace density
`T·Γ(T/2)/(|S|^{1/2}·π^{T/2}·Γ(1+T)·2^{1+T})·exp(-√(βᵀS⁻¹β)/2)`. If
`v ~ Gamma(shape (T+1)/2, rate 1/8)` and `β ∣ v ~ N_T(0, v·S)`, then `β` has that density;
moreover `E[β] = 0`, `Var(β) = 4(T+1)·S`, and for `T = 1` the density is the double-exponential
`(2√(4S))⁻¹·exp(-|β|/√(4S))` with variance `8S`, the single-trait Bayesian LASSO prior.
Gianola–Fernando, Genetics 214 (2020), Equations (7)–(13),
https://doi.org/10.1534/genetics.119.302934. -/
theorem_wanted multivariateLaplace_normalScaleMixture (T : ℕ) (hT : 1 ≤ T)
    (S : Matrix (Fin T) (Fin T) ℝ) (hS : S.PosDef) :
  (multivariateLaplacePrior T S =
    volume.withDensity
      (fun β => ENNReal.ofReal (multivariateLaplacePDFReal T S β))) ∧
  ((∫ β, β ∂multivariateLaplacePrior T S) = 0) ∧
  (∀ i j, ProbabilityTheory.covariance (fun β => β i) (fun β => β j)
    (multivariateLaplacePrior T S) = 4 * ((T : ℝ) + 1) * S i j) ∧
  (∀ (S₁ : Matrix (Fin 1) (Fin 1) ℝ) (_ : S₁.PosDef) (β₁ : EuclideanSpace ℝ (Fin 1)),
    multivariateLaplacePDFReal 1 S₁ β₁ =
      (1 / (2 * Real.sqrt (4 * S₁ 0 0))) *
        Real.exp (-|β₁ 0| / Real.sqrt (4 * S₁ 0 0))) ∧
  (∀ (S₁ : Matrix (Fin 1) (Fin 1) ℝ) (_ : S₁.PosDef),
    ProbabilityTheory.variance (fun β => β 0) (multivariateLaplacePrior 1 S₁) =
      8 * S₁ 0 0)
