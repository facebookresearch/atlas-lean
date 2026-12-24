/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Omics.RatioOfCorrelatedGammasRegression
import Mathlib.Tactic.NormNum

/-! # Tests for ratio-of-correlated-gammas regression

* For every real $\alpha$, at $\gamma = 0$ and $\rho = 0$ the RCG log-likelihood of any sample is
  the sum of the logarithms of `betaPDFReal α α` at the beta values.
* The one-observation sample with $b = 1/2$ has log-likelihood $0$ at $\alpha = 1$, $\rho = 0$,
  $\gamma = 0$.
* For the empty sample, the log-likelihood, the observed information and every Wald statistic are
  $0$, and every shape $\alpha > 0$ with correlation $0 < \rho < 1$ and any $\gamma$ is a
  maximum-likelihood estimate.
* Adding the same vector to both coefficient vectors of the rates leaves the log-likelihood in the
  rates unchanged.
* For two covariates with $\zeta_m = e_1$ and $\zeta_u = 0$, covariate $0$ is unassociated and
  covariate $1$ is not, at shape $1$; at shape $0$ covariate $1$ is unassociated.
* With $\zeta_m = e_0 \log 2$, $\zeta_u = 0$ and $x_0 = 1$ the mean ratio is $2$.
-/

open ProbabilityTheory ProbabilityTheory.WicksellKibble
open Domains.Biology.Omics.RatioOfCorrelatedGammasRegression

namespace DomainsTest.Biology.Omics.RatioOfCorrelatedGammasRegression

/-- For every real $\alpha$, at $\gamma = 0$ and $\rho = 0$ the RCG log-likelihood of every sample
is the sum over the sample of the logarithms of `betaPDFReal α α` at the beta values. -/
example {ι : Type*} [Fintype ι] (α : ℝ) (n : ℕ) (z : ℕ → ℝ × (ι → ℝ)) :
    rcgLogLikelihood α 0 0 n z = ∑ i ∈ Finset.range n, Real.log (betaPDFReal α α (z i).1) := by
  simp [rcgLogLikelihood, rcgDensity, ratioPDFReal_one_zero]

/-- The sample of one observation with beta value $1/2$ has log-likelihood $0$ at $\alpha = 1$,
$\rho = 0$ and $\gamma = 0$. -/
example : rcgLogLikelihood 1 0 (0 : EuclideanSpace ℝ (Fin 1)) 1 (fun _ => (1 / 2, fun _ => 1)) =
    0 := by
  norm_num [rcgLogLikelihood, rcgDensity, ratioPDFReal_one_zero, betaPDFReal, beta,
    one_add_one_eq_two, Real.Gamma_two]

/-- The empty sample has log-likelihood $0$. -/
example {ι : Type*} [Fintype ι] (α ρ : ℝ) (γ : EuclideanSpace ℝ ι) (z : ℕ → ℝ × (ι → ℝ)) :
    rcgLogLikelihood α ρ γ 0 z = 0 := by
  simp [rcgLogLikelihood]

/-- The empty sample has observed information $0$. -/
example {ι : Type*} [Fintype ι] (α ρ : ℝ) (γ : EuclideanSpace ℝ ι) (z : ℕ → ℝ × (ι → ℝ)) :
    rcgObservedInformation α ρ 0 z γ = 0 := by
  simp [rcgObservedInformation]

/-- For the empty sample every Wald statistic is $0$. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] (α ρ : ℝ) (γ : EuclideanSpace ℝ ι)
    (z : ℕ → ℝ × (ι → ℝ)) (k : ι) : rcgWaldStatistic α ρ 0 z γ k = 0 := by
  simp [rcgWaldStatistic, rcgObservedInformation]

/-- For the empty sample, every shape $\alpha > 0$ with correlation $0 < \rho < 1$ and every
coefficient vector $\gamma$ is a maximum-likelihood estimate. -/
example {ι : Type*} [Fintype ι] {α ρ : ℝ} (hα : 0 < α) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (γ : EuclideanSpace ℝ ι) (z : ℕ → ℝ × (ι → ℝ)) : IsMaxLikelihoodEstimate 0 z α ρ γ :=
  ⟨hα, hρ₀, hρ₁, fun _ _ _ _ _ _ => by simp [rcgLogLikelihood]⟩

/-- Adding the same vector $\delta$ to both coefficient vectors of the rates leaves the
log-likelihood in the rates unchanged. -/
example {ι : Type*} [Fintype ι] (α ρ : ℝ) (ζm ζu δ : EuclideanSpace ℝ ι) (n : ℕ)
    (z : ℕ → ℝ × (ι → ℝ)) :
    rateLogLikelihood α ρ (ζm + δ) (ζu + δ) n z = rateLogLikelihood α ρ ζm ζu n z :=
  rateLogLikelihood_eq_of_sub_eq α ρ (by abel) n z

/-- At shape $1$, with $\zeta_m = e_1$ and $\zeta_u = 0$, covariate $0$ is unassociated. -/
example : IsUnassociated 1 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 0 := by
  rw [isUnassociated_iff one_ne_zero]
  simp

/-- At shape $1$, with $\zeta_m = e_1$ and $\zeta_u = 0$, covariate $1$ is not unassociated. -/
example : ¬ IsUnassociated 1 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 1 := by
  rw [isUnassociated_iff one_ne_zero]
  simp

/-- At shape $0$, with $\zeta_m = e_1$ and $\zeta_u = 0$, covariate $1$ is unassociated. -/
example : IsUnassociated 0 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 1 := by
  intro x t
  simp [meanMethylated, meanUnmethylated]

/-- With $\zeta_m = e_0 \log 2$, $\zeta_u = 0$, shape $1$ and the covariate vector $(1)$, the
mean ratio $\mathrm E(U \mid x)/\mathrm E(M \mid x)$ is $2$. -/
example : meanUnmethylated 1 0 (fun _ : Fin 1 => 1) /
    meanMethylated 1 (EuclideanSpace.single (0 : Fin 1) (Real.log 2)) (fun _ => 1) = 2 := by
  rw [meanUnmethylated_div_meanMethylated one_ne_zero]
  simp [Real.exp_log]

end DomainsTest.Biology.Omics.RatioOfCorrelatedGammasRegression
