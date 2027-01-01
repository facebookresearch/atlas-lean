/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianDensity

/-!
# Euler likelihood of the reporter diffusion model

For the diffusion approximation of reporter-gene mRNA `M` and protein `P` dynamics
(`WantedExt.Biology.ReporterDiffusionModelWanted.reporterDiffusionModel`), the Euler scheme
approximates the transition density between consecutive observations by a bivariate normal
density whose mean and covariance are the model's drift and squared volatility at the earlier
observation, scaled by the time step. The approximate likelihood of a series of observations is
the product of these densities.

## Main definitions

* `eulerLikelihood`: the approximate likelihood of observations `y₀, …, yₙ` at times
  `t₀, …, tₙ`.

## Conventions

* The observations are pairs `y i = (M(tᵢ), P(tᵢ))` of reals indexed by `Fin (n + 1)`, at times
  `t i`; the likelihood is the product over the `n` steps from `t i` to `t (i + 1)`.
* The bivariate normal density is `MetaMathlibExt.multivariateGaussianPDFReal` on
  `EuclideanSpace ℝ (Fin 2)`, with the coordinates `(M, P)` written `!₂[M, P]`.
-/

public section

namespace Domains.Biology.Transcriptomics.ReporterEulerLikelihood

/-- **Euler likelihood of the reporter diffusion model.** For the reporter diffusion model with
transcription function $\tau$, translation rate $\alpha$, degradation rates $\delta_m, \delta_p$ and
measurement scales $s_M, s_P$, the drifts are $\zeta_M = \tau(t) - \delta_m M$ and
$\zeta_P = \alpha M - \delta_p P$, and the volatilities are
$\sigma_M = s_M^{1/2} (\tau(t) + \delta_m M)^{1/2}$ and
$\sigma_P = s_P^{1/2} (\alpha M + \delta_p P)^{1/2}$. For observations
$y_i = (M(t_i), P(t_i))$, $i = 0, \dots, n$, with $\Delta t_i = t_{i+1} - t_i$, the transition
density from $y_i$ to $y_{i+1}$ is approximated by the bivariate normal density with mean
$y_i + (\zeta_M, \zeta_P) \Delta t_i$ and covariance
$\mathrm{diag}(\sigma_M^2, \sigma_P^2)\, \Delta t_i$, all evaluated at $y_i$ and $t_i$, and the
approximate likelihood is the product of these densities over $i$.

The reporter diffusion model's parameter domain, $\tau \ge 0$ and
$\alpha, \delta_m, \delta_p, s_M, s_P > 0$, and increasing observation times, implied by the time
steps $\Delta t_i = t_{i+1} - t_i$, are kept as hypotheses that the formula does not use. Where a
total jump rate $\tau(t_i) + \delta_m M$ or $\alpha M + \delta_p P$ is zero or negative (the square
root reads a negative number as $0$), the covariance matrix is singular and the density is read as
$0$, the convention of `MetaMathlibExt.multivariateGaussianPDFReal`; this reading is introduced
here.

Source: as defined on the repository page *Euler likelihood of the reporter diffusion model*
(`euler-likelihood-of-the-reporter-diffusion-model.md` in
`reporter-gene-transcription-reconstruction` under
`graph/roadmap/Biology/systems-biology/identifiability-and-inference`), which credits
[B. Finkenstädt et al., *Reconstruction of transcriptional dynamics from gene reporter data using
differential equations* (Section 2, Eq. (4))][finkenstadt2008reconstruction]
(not read; unverified). -/
@[expose] noncomputable def eulerLikelihood (τ : ℝ → ℝ) (α δm δp sM sP : ℝ)
    (_hτ : ∀ t, 0 ≤ τ t) (_hα : 0 < α) (_hδm : 0 < δm) (_hδp : 0 < δp) (_hsM : 0 < sM)
    (_hsP : 0 < sP) {n : ℕ} (t : Fin (n + 1) → ℝ) (_ht : StrictMono t)
    (y : Fin (n + 1) → ℝ × ℝ) : ℝ :=
  ∏ i : Fin n,
    let s := t i.castSucc
    let Δ := t i.succ - s
    let M := (y i.castSucc).1
    let P := (y i.castSucc).2
    let ζM := τ s - δm * M
    let ζP := α * M - δp * P
    let σM := Real.sqrt sM * Real.sqrt (τ s + δm * M)
    let σP := Real.sqrt sP * Real.sqrt (α * M + δp * P)
    MetaMathlibExt.multivariateGaussianPDFReal !₂[M + ζM * Δ, P + ζP * Δ]
      (Matrix.diagonal ![σM ^ 2 * Δ, σP ^ 2 * Δ]) !₂[(y i.succ).1, (y i.succ).2]

end Domains.Biology.Transcriptomics.ReporterEulerLikelihood
