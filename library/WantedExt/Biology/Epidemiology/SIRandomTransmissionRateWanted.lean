/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIRandomTransmissionRateCIR

/-!
# Laplace transform and long-run behaviour of the CIR transmission intensity

Two claims of the repository page on the SI epidemic with a random transmission rate
`Domains.Biology.Epidemiology.SIRandomTransmissionRate.IsSIPath`, for a Cox–Ingersoll–Ross
transmission rate given as a solution of the stochastic differential equation
`dP = κ(η - P) dt + σ √P dW` in the form
`Domains.Biology.CancerGenomics.BiomarkerSheddingSDE.IsSolutionFrom`, with `κ, σ > 0` (bundled in
`CIRParams`), `η > 0` and a start `p₀ > 0`:

* `laplace_transform_cir`: the Laplace transform of the integrated intensity at `λ ∈ (0, λc)` is
  `exp (A(t, λ) + B(t, λ) p₀)` (`CIRParams.cumulant`), and hence the time at which it first
  reaches a threshold satisfies the corresponding Chernoff bound.
* `no_intervention_cir`: without intervention, the integrated intensity tends to infinity and the
  susceptible fraction tends to `0`, almost surely.
-/

public section

namespace WantedExt.Biology.Epidemiology.SIRandomTransmissionRateWanted

open Set Filter Topology Real MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open Domains.Biology.Epidemiology.SIRandomTransmissionRate
open Domains.Biology.CancerGenomics.BiomarkerSheddingSDE (IsSolutionFrom)

/-- **Laplace transform of the integrated CIR transmission intensity.** With no intervention
($\varphi \equiv 1$), so that $H_t = \int_0^t P_s\,ds$, and the Cox–Ingersoll–Ross process
$dP_t = \kappa(\eta - P_t)\,dt + \sigma\sqrt{P_t}\,dW_t$, the repository page states that for
$0 < \lambda < \lambda_c = \kappa^2/(2\sigma^2)$

$$\mathbb E[e^{\lambda H_t} \mid P_0 = p_0] = \exp\{A(t, \lambda) + B(t, \lambda) p_0\},$$

where, with $\gamma = \sqrt{\kappa^2 - 2\sigma^2\lambda}$,
$B(t, \lambda) = 2\lambda(e^{\gamma t} - 1)/((\gamma + \kappa)(e^{\gamma t} - 1) + 2\gamma)$ and
$A(t, \lambda) = (2\kappa\eta/\sigma^2)
\ln(2\gamma e^{(\gamma + \kappa)t/2}/((\gamma + \kappa)(e^{\gamma t} - 1) + 2\gamma))$; and that
hence, for the time $\tau$ at which $H$ first reaches a threshold $M$,

$$\mathbb P(\tau \le t) \le \inf_{0 < \lambda < \lambda_c}
\exp\{-\lambda M + A(t, \lambda) + B(t, \lambda) p_0\}.$$

The following readings are introduced here. The Cox–Ingersoll–Ross process is a nonnegative
solution with continuous paths, started at the deterministic value $p_0$, of the integral form of
its equation driven by a Brownian motion adapted to the filtration with increments independent of
the past, with the square root of the Itô integrand read through the real square root; the
conditioning on $P_0 = p_0$ is the start at $p_0$. The parameters $\kappa, \eta, \sigma$ and the
initial value $p_0$ are positive. The time $\tau$ is the infimum of the times $s \ge 0$ with
$H_s \ge M$, and it is infinite when there is no such time.

Source: as stated on the repository page
[Asymptotic susceptible fraction under CIR and Jacobi transmission rates](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/stochastic-differential-equation-models/stochastic-differential-epidemic-models/si-epidemics-with-stochastic-transmission-rate/asymptotic-susceptible-fraction-under-cir-and-jacobi-transmission-rates.md),
which credits L. A. Valencia, R. A. Morán-Vásquez and D. H. Cataño Salazar, [*Modeling
transmission intensity in SI epidemics via CIR and Jacobi processes: Asymptotic results and
preliminary intervention strategies*, Mathematical Biosciences and Engineering 23 (2026),
1995–2017][valencia2026modeling], with locators from its preprint version, arXiv:2604.02224 (2026)
(Proposition 2.1, Theorems 2.2–2.3, Lemmas 2.4–2.5, Propositions 2.6–2.7, Corollary 2.8,
Proposition 2.9) (not read; unverified). -/
theorem_wanted laplace_transform_cir {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W μ)
    (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance)
      (F s) μ)
    (p : CIRParams) (hη : 0 < p.η) {p₀ : ℝ} (hp₀ : 0 < p₀) {P : ℝ≥0 → Ω → ℝ}
    (hP : IsSolutionFrom μ F W (fun _ => p.κ * p.η) p.κ (fun y => p.σ * √y) 0 p₀ P)
    (hnn : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ P t ω) (t : ℝ≥0) :
    (∀ l : Ioo (0 : ℝ) p.criticalRate,
      ∫ ω, exp (l * ∫ s in (0 : ℝ)..t, P s.toNNReal ω) ∂μ = exp (p.cumulant p₀ t l)) ∧
    ∀ M : ℝ, μ.real {ω | (⨅ (s : ℝ≥0) (_ : M ≤ ∫ u in (0 : ℝ)..s, P u.toNNReal ω),
        (s : ℝ≥0∞)) ≤ t} ≤
      ⨅ l : Ioo (0 : ℝ) p.criticalRate, exp (p.chernoffExponent p₀ t M l)

/-- **Divergence of the integrated CIR transmission intensity without intervention.** If
$\varphi \equiv 1$ and $P$ is an ergodic Markov process with a unique stationary law $\pi$ on
$(0, \infty)$ of finite positive mean, the repository page states that $H_\infty = \infty$
almost surely and $S_\infty = 0$ almost surely.

The following readings are introduced here. The statement is made for the Cox–Ingersoll–Ross
transmission rate $dP_t = \kappa(\eta - P_t)\,dt + \sigma\sqrt{P_t}\,dW_t$ with
$\kappa, \eta, \sigma > 0$ started at $p_0 > 0$, an ergodic Markov process whose unique stationary
law on $(0, \infty)$ is a Gamma law of mean $\eta$: a narrower class of rates than the page's, with
the same conclusion. The process is a nonnegative solution with continuous paths, started at
$p_0$, of the integral form of its equation driven by a Brownian motion adapted to the filtration
with increments independent of the past, with the square root read as the real square root.
$H_\infty = \infty$ is the divergence of $H_t = \int_0^t P_s\,ds$ to infinity, and
$S_\infty = 0$ is the convergence to $0$ of every solution of the SI equation driven by the path,
for every initial fraction $s_0 \in (0, 1)$.

Source: as stated on the repository page
[Asymptotic susceptible fraction under CIR and Jacobi transmission rates](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/stochastic-differential-equation-models/stochastic-differential-epidemic-models/si-epidemics-with-stochastic-transmission-rate/asymptotic-susceptible-fraction-under-cir-and-jacobi-transmission-rates.md),
which credits L. A. Valencia, R. A. Morán-Vásquez and D. H. Cataño Salazar, [*Modeling
transmission intensity in SI epidemics via CIR and Jacobi processes: Asymptotic results and
preliminary intervention strategies*, Mathematical Biosciences and Engineering 23 (2026),
1995–2017][valencia2026modeling], with locators from its preprint version, arXiv:2604.02224 (2026)
(Proposition 2.1, Theorems 2.2–2.3, Lemmas 2.4–2.5, Propositions 2.6–2.7, Corollary 2.8,
Proposition 2.9) (not read; unverified). -/
theorem_wanted no_intervention_cir {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W μ)
    (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance)
      (F s) μ)
    (p : CIRParams) (hη : 0 < p.η) {p₀ : ℝ} (hp₀ : 0 < p₀) {P : ℝ≥0 → Ω → ℝ}
    (hP : IsSolutionFrom μ F W (fun _ => p.κ * p.η) p.κ (fun y => p.σ * √y) 0 p₀ P)
    (hnn : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ P t ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => ∫ s in (0 : ℝ)..t, P s.toNNReal ω) atTop atTop ∧
      ∀ s₀ ∈ Ioo (0 : ℝ) 1, ∀ S, IsSIPath (fun t => P t.toNNReal ω) s₀ S →
        Tendsto S atTop (𝓝 0)

end WantedExt.Biology.Epidemiology.SIRandomTransmissionRateWanted
