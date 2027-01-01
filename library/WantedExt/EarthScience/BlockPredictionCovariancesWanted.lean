/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.EarthScience.ObservationFootprint
public import MathlibExt.Probability.KrigingVariance
public import MathlibExt.Probability.Statistics.CovarianceMatrix

public section

namespace WantedExt.EarthScience.BlockPredictionCovariancesWanted

open MeasureTheory Matrix
open scoped BigOperators
open ObservationFootprint (Observation)
open SpatialSupport (IsObservationSupport supportedValue)
open ProbabilityTheory (covariance variance)
open MathlibExt.Probability.Finance.PortfolioVariance (covMatrix)
open MathlibExt.Probability.KrigingVariance (krigingErrorVariance)

/-- **Covariances for a block prediction target.** Let $X_i$ be the measured values of fixed
observations of a real field $Z$ on a domain $D$. The measurable outcome space carries a
probability law, and the observations and target components are square-integrable, so their
covariances are finite. Sites $t_k\in D$ with fixed weights $b_k\geq 0$ and $\sum_k b_k=1$
give the target $T_B=\sum_k b_k Z(t_k)$ at every outcome.

The observations alone determine $K_{ij}=\operatorname{Cov}(X_i,X_j)$. For this target,
$(c_B)_i=\operatorname{Cov}(X_i,T_B)=\sum_k b_k\operatorname{Cov}(X_i,Z(t_k))$ and
$\sigma_B^2=\operatorname{Var}(T_B)=\sum_{k,\ell}b_k b_\ell
\operatorname{Cov}(Z(t_k),Z(t_\ell))$.

If all observations and target components have a common unknown mean, the prediction error
$e_w=(\sum_i w_i X_i)-T_B$ has mean zero whenever $\sum_i w_i=1$. Among such weights,
$w$ minimizes the error variance if and only if $Kw+\lambda\mathbf{1}=c_B$ for some real
$\lambda$. The error variance at unit-sum weights is
$\sigma_B^2+w^{\mathsf T}Kw-2w^{\mathsf T}c_B$. A single site $s$ of weight one gives
the point target $Z(s)$, its observation-to-point covariances, and its point variance.

Sources: D. G. Rossiter, *An introduction to applied geostatistics*, Lecture 5;
*Choosing the Discretization Level for Block Property Estimation*. -/
theorem_wanted blockPredictionCovariances
    {S Ω : Type*} [_mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [_hP : IsProbabilityMeasure P] {D : Set S} (Z : S → Ω → ℝ)
    {n : ℕ} (obs : Fin n → Observation D Z)
    (_hX : ∀ i, MemLp (obs i).value 2 P) :
    let X : Fin n → Ω → ℝ := fun i => (obs i).value
    let K := covMatrix P X
    (∀ (m : ℕ) (t : Fin m → S) (b : Fin m → ℝ)
        (_hb : IsObservationSupport D t b) (_hZ : ∀ k, MemLp (Z (t k)) 2 P),
      let T := supportedValue t b Z
      let c : Fin n → ℝ := fun i => ∑ k, b k * covariance (X i) (Z (t k)) P
      let σ2 : ℝ := ∑ k, ∑ l, (b k * b l) * covariance (Z (t k)) (Z (t l)) P
      let err : (Fin n → ℝ) → Ω → ℝ := fun w ω => (∑ i, w i * X i ω) - T ω
      T = (fun ω => ∑ k, b k * Z (t k) ω) ∧
        (∀ i, covariance (X i) T P = c i) ∧
        variance T P = σ2 ∧
        ∀ (a : ℝ) (_hXmean : ∀ i, (∫ ω, X i ω ∂P) = a)
            (_hZmean : ∀ k, (∫ ω, Z (t k) ω ∂P) = a)
            (w : Fin n → ℝ) (_hw : (∑ i, w i) = 1),
          (∫ ω, err w ω ∂P) = 0 ∧
            ((∀ v : Fin n → ℝ, (∑ i, v i) = 1 →
                variance (err w) P ≤ variance (err v) P) ↔
              ∃ lam : ℝ, K *ᵥ w + lam • (1 : Fin n → ℝ) = c) ∧
            variance (err w) P = krigingErrorVariance σ2 K c w) ∧
    (∀ (s : S) (_hs : s ∈ D) (_hZs : MemLp (Z s) 2 P),
      let T := supportedValue (fun _ : Fin 1 => s) (fun _ => 1) Z
      T = Z s ∧
        (∀ i, covariance (X i) T P = covariance (X i) (Z s) P) ∧
        variance T P = variance (Z s) P)

end WantedExt.EarthScience.BlockPredictionCovariancesWanted
