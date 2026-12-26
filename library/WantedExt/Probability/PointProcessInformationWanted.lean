/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.PoissonPointProcess
public import MathlibExt.Probability.Statistics.FisherInformation

/-! # The information of the point-process likelihood -/

public section

open MeasureTheory
open MathlibExt.Probability.PoissonPointProcess (poissonPointProcess)
open MathlibExt.Probability.Statistics.FisherInformation (fisherInformation)

namespace WantedExt.Probability.PointProcessInformationWanted

/-- **Information of the point-process likelihood.** Let $\mu$ be a measure on a measurable space
$E$ and, for each real $t$, let $u(\cdot\,;t) \ge 0$ be a measurable function on $E$; write
$\partial_\theta u(x;\theta)$ for the derivative of $t \mapsto u(x;t)$ at $\theta$. Suppose that
$t \mapsto u(x;t)$ is differentiable at $\theta$ for every $x$, that
$x \mapsto \partial_\theta u(x;\theta)$ is measurable, that $u(\cdot\,;\theta)$ and
$x \mapsto (\partial_\theta u(x;\theta))^2 / u(x;\theta)$, read as $0$ where $u(x;\theta) = 0$,
are integrable, and that $t \mapsto \int u(x;t)\, d\mu(x)$ has derivative
$\int \partial_\theta u(x;\theta)\, d\mu(x)$ at $\theta$. Let $\eta$ be a Poisson point process with
the finite intensity measure $\nu$ of density $u(\cdot\,;\theta)$ with respect to $\mu$, and let
$\ell(t;\eta) = \int \log u(x;t)\, d\eta(x) - \int u(x;t)\, d\mu(x)$ be the logarithm of the
point-process likelihood. Then the information of the point-process likelihood at $\theta$ is
$$\mathbb{E}\big[(\partial_\theta \ell(\theta;\eta))^2\big]
  = \int \frac{(\partial_\theta u(x;\theta))^2}{u(x;\theta)}\, d\mu(x).$$

The source states this for a vector parameter, as the matrix identity
$I_{ij}(\theta) = \int \partial_{\theta_i} u\, \partial_{\theta_j} u / u\, dx$ for Lebesgue measure
on a domain; it says that its two expressions for the information agree under regularity
conditions, which it does not list (p. 11).

Source: [C. E. Miles, S. A. McKinley, F. Ding, R. B. Lehoucq, *Inferring stochastic rates from
heterogeneous snapshots of particle positions* (§3.1, (12) and Theorem 3.1, p. 11; (15)–(16),
p. 12)][miles2023snapshots]. -/
theorem_wanted integral_sq_score_eq_fisherInformation {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (u : ℝ → E → ℝ) (θ : ℝ) (hu : ∀ t x, 0 ≤ u t x)
    (hmeas : ∀ t, Measurable (u t)) (hdiff : ∀ x, DifferentiableAt ℝ (fun t => u t x) θ)
    (hderiv : Measurable fun x => deriv (fun t => u t x) θ) (hint : Integrable (u θ) μ)
    (hI : Integrable (fun x => deriv (fun t => u t x) θ ^ 2 / u θ x) μ)
    (hcomm : HasDerivAt (fun t => ∫ x, u t x ∂μ) (∫ x, deriv (fun t => u t x) θ ∂μ) θ)
    (ν : Measure E) [IsFiniteMeasure ν]
    (hν : ν = μ.withDensity fun x => ENNReal.ofReal (u θ x)) :
    ∫ η, deriv (fun t => ∫ x, Real.log (u t x) ∂η - ∫ x, u t x ∂μ) θ ^ 2
        ∂(poissonPointProcess ν) =
      fisherInformation μ u θ

end WantedExt.Probability.PointProcessInformationWanted
