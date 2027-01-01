/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BayesianInverse.EnsembleKalman
public import CSLibExt.MachineLearning.Sequence.KalmanFilter
public import Mathlib.Probability.HasLaw
public import Mathlib.LinearAlgebra.Matrix.PosDef

open MeasureTheory ProbabilityTheory Matrix
open MathlibExt.Probability.BayesianInverse

namespace MathlibExt.EarthScience.PerturbedObservationEnkfWanted

@[expose] public section

set_option autoImplicit false

noncomputable def sampleCrossCov (n m J : ℕ)
    (u : Fin J → EuclideanSpace ℝ (Fin n))
    (v : Fin J → EuclideanSpace ℝ (Fin m)) : Matrix (Fin n) (Fin m) ℝ :=
  ((J : ℝ) - 1)⁻¹ • ∑ j, Matrix.of fun a b =>
    (u j - ensembleMean u) a * (v j - ensembleMean v) b

/-- **Perturbed-observation ensemble Kalman filter cycle.** The data are forecast and analysis
ensembles at every time `k : ℕ`, starting from an initial forecast ensemble of `J ≥ 2` states.
Their defining conditions are `xᶠ₀ = x₀`,
`xᵃₖⱼ = xᶠₖⱼ + Kₖ (yₖ + ηₖⱼ - Hₖ(xᶠₖⱼ))`, and
`xᶠₖ₊₁ⱼ = Mₖ(xᵃₖⱼ) + ξₖⱼ`. Here `Cˣʸₖ` and `Cʸʸₖ` are sums of outer products of deviations
from `ensembleMean`, normalized by `1 / (J - 1)`, and `Kₖ = Cˣʸₖ (Cʸʸₖ + Rₖ)⁻¹`.
The observation covariance `Cʸʸₖ` is positive semidefinite. Every `Rₖ` is assumed positive
definite, so `Cʸʸₖ + Rₖ` is positive definite and invertible. Observation perturbations are
i.i.d. `N(0, Rₖ)` across members at each time; model errors have law `N(0, Qₖ)`.

The stochastic formulation assumes measurable forecast and observation maps and positive
semidefinite model-error covariances `Qₖ`; `HasLaw` includes almost-everywhere measurability of
the noises. The ensembles are almost-everywhere measurable, and their cycle equations hold
pointwise. No independence across times or for the model errors is asserted.

The analysis equals `ekiStep` with covariance `((J - 1) / J) • Rₖ`, compensating for that
declaration's `1 / J` normalization. For a linear observation matrix `L`, each analysis member
equals the mean of `KalmanFilter.update` with prior mean that forecast member, empirical state
covariance, and perturbed datum. This identifies the update formula without asserting that the
finite ensemble is an exact posterior. Only evaluations of the nonlinear maps are used.

Sources: G. Evensen, *Data Assimilation: The Ensemble Kalman Filter*, 2nd ed. (2009), Chapter 4,
[DOI:10.1007/978-3-642-03711-5](https://doi.org/10.1007/978-3-642-03711-5);
K. Law, A. Stuart, and K. Zygalakis, *Data Assimilation: A Mathematical Introduction* (2015),
Section 4.2.3, [DOI:10.1007/978-3-319-20325-6](https://doi.org/10.1007/978-3-319-20325-6). -/
public def_wanted perturbedObservationEnkf_cycle (n m J : ℕ) (hJ : 2 ≤ J)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hM : ∀ k, Measurable (M k)) (hH : ∀ k, Measurable (H k))
    (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ k, (Q k).PosSemidef) (hR : ∀ k, (R k).PosDef)
    (y : ℕ → EuclideanSpace ℝ (Fin m))
    (η : ℕ → Fin J → Ω → EuclideanSpace ℝ (Fin m))
    (ξ : ℕ → Fin J → Ω → EuclideanSpace ℝ (Fin n))
    (hη : ∀ k j, HasLaw (η k j) (multivariateGaussian 0 (R k)) μ)
    (hη_indep : ∀ k, iIndepFun (η k) μ)
    (hξ : ∀ k j, HasLaw (ξ k j) (multivariateGaussian 0 (Q k)) μ)
    (x₀ : Fin J → EuclideanSpace ℝ (Fin n)) :
    { ensembles : (ℕ → Ω → Fin J → EuclideanSpace ℝ (Fin n)) ×
        (ℕ → Ω → Fin J → EuclideanSpace ℝ (Fin n)) //
      let f := ensembles.1
      let a := ensembles.2
      (∀ ω, f 0 ω = x₀) ∧
      (∀ k j, AEMeasurable (fun ω => f k ω j) μ ∧
        AEMeasurable (fun ω => a k ω j) μ) ∧
      ∀ k ω,
        let u := f k ω
        let v := H k ∘ u
        let Cxy := sampleCrossCov n m J u v
        let Cyy := sampleCrossCov m m J v v
        let K := Cxy * (Cyy + R k)⁻¹
        Cyy.PosSemidef ∧ (Cyy + R k).PosDef ∧ IsUnit (Cyy + R k) ∧
        (∀ j, a k ω j = u j + toEuclideanLin K (y k + η k j ω - H k (u j))) ∧
        (∀ j, f (k + 1) ω j = M k (a k ω j) + ξ k j ω) ∧
        a k ω = ekiStep (H k) ((((J : ℝ) - 1) / (J : ℝ)) • toEuclideanLin (R k))
          u (fun j => y k + η k j ω) ∧
        ∀ L : Matrix (Fin m) (Fin n) ℝ, H k = toEuclideanLin L →
          ∀ j, a k ω j =
            (Cslib.MachineLearning.Sequence.KalmanFilter.update L (R k) (y k + η k j ω)
              ⟨u j, sampleCrossCov n n J u u⟩).mean }

end

end MathlibExt.EarthScience.PerturbedObservationEnkfWanted
