/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Regression.LeastSquares

/-! # Random-features ridge regression (wanted statement)

The random-features ridge estimator of Mei and Montanari: a linear readout over `N`
random nonlinear features `σ(⟪x, θ_j⟫/√d)` fitted by ridge regression, studied with
i.i.d. uniform spherical covariates and weights in the proportional regime `N/d → ψ₁`,
`n/d → ψ₂`. The estimator and its defining equations are stated here; the sampling and
asymptotic context is not part of the definition.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.RandomFeaturesRidge

open Matrix Finset Real
open Cslib.MachineLearning.LeastSquares

noncomputable def featureMatrix (n N d : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (Θ : Matrix (Fin N) (Fin d) ℝ) (σ : ℝ → ℝ) : Matrix (Fin n) (Fin N) ℝ :=
  fun i j => σ ((X i ⬝ᵥ Θ j) / Real.sqrt (d : ℝ)) / Real.sqrt (d : ℝ)

/-- **Random-features ridge estimator.** Let `n, N, d ≥ 1`, let `X ∈ ℝⁿˣᵈ` and `Θ ∈ ℝᴺˣᵈ`
have rows on the sphere of radius `√d` (`(X i ⬝ᵥ X i) = d`), let `σ : ℝ → ℝ` be measurable
and `λ > 0`. With the normalized feature matrix `Z_{ij} = σ(⟪x_i, θ_j⟫/√d)/√d`
(`featureMatrix`), the estimator is `f̂(x) = ∑_j â_j σ(⟪x, θ_j⟫/√d)`, where the coefficients
`â` minimize `(1/n)∑_i (y_i − ∑_j a_j σ(⟪x_i, θ_j⟫/√d))² + (Nλ/d)‖a‖²`, stated here as
minimizing `ridge (√d • Z) y (nNλ/d)` (which is `n` times that objective, hence has the same
minimizers). For `λ > 0` this minimizer is unique, hence equals
`ridgeEstimate (√d • Z) y (nNλ/d)` (S. Mei and A. Montanari, *The generalization error of
random features regression: precise asymptotics and the double descent curve*,
Communications on Pure and Applied Mathematics 75(4) (2022), 667–766, Section 1,
Equations (1)–(2), https://doi.org/10.1002/cpa.22008). -/
public def_wanted randomFeaturesRidgeEstimator (n N d : ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) (Θ : Matrix (Fin N) (Fin d) ℝ)
    (y : Fin n → ℝ) (σ : ℝ → ℝ) (lam : ℝ)
    (hn : 1 ≤ n) (hN : 1 ≤ N) (hd : 1 ≤ d)
    (hX : ∀ i, (X i ⬝ᵥ X i) = (d : ℝ)) (hΘ : ∀ j, (Θ j ⬝ᵥ Θ j) = (d : ℝ))
    (hσ : Measurable σ) (hlam : 0 < lam) :
    { f : (Fin d → ℝ) → ℝ //
      ∃ a : Fin N → ℝ,
        f = (fun x => ∑ j, a j * σ ((x ⬝ᵥ Θ j) / Real.sqrt (d : ℝ))) ∧
        ∀ b : Fin N → ℝ,
          ridge (Real.sqrt (d : ℝ) • featureMatrix n N d X Θ σ) y
              ((n : ℝ) * (N : ℝ) * lam / (d : ℝ)) a ≤
          ridge (Real.sqrt (d : ℝ) • featureMatrix n N d X Θ σ) y
              ((n : ℝ) * (N : ℝ) * lam / (d : ℝ)) b }

end Cslib.MachineLearning.RandomFeaturesRidge
