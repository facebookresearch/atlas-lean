/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.MutationalSignatures.PowerPosterior
public import MathlibExt.Probability.Distributions.Dirichlet
public import MathlibExt.Probability.Distributions.InverseGamma

/-!
# A compressive hyperprior for selecting the number of signatures

In the Poisson NMF model, each latent process `k` gets a scale `μ_k`: its loadings are gamma
distributed with shape `a` and rate `a / μ_k`, its signature is Dirichlet distributed, and `μ_k`
has an inverse-gamma prior whose hyperparameters are set by a pseudo-sample size `J₀` and a small
value `ε`.

## Main definitions

* `compressiveHyperprior`: the reference measure and prior density of the hierarchical prior, in
  the form the power posterior of the Poisson NMF model takes them, and that power posterior.

## Implementation notes

The parameter is a pair of Poisson NMF parameters (`Params`) and the scales `μ : K → ℝ`. The page's
proposition, on the full conditional law of `μ_k`, is not stated here.

## References

* [C. Xue et al., *Robust discovery of mutational signatures using power posteriors* (Methods,
  Eqs. (3)–(5)) (not read; unverified)][xue2026robust]
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.CompressiveHyperprior

open MeasureTheory ProbabilityTheory
open Cslib.Bioinformatics.MutationalSignatures.PoissonNMF
open scoped ENNReal

/-- **Compressive hyperprior for signature-number selection.** In the Poisson NMF model with
samples `J`, candidate processes `K` and mutation types `Fin (n + 1)`, the compressive hyperprior
with Dirichlet parameter $\alpha_0$, gamma shape $a$, pseudo-sample size $J_0$ and value
$\varepsilon$ (all positive on the page) is the hierarchical prior

$$R_k \sim \mathrm{Dirichlet}(\alpha_0, \dots, \alpha_0), \qquad
L_{jk} \mid \mu_k \sim \mathrm{Gamma}(a, a/\mu_k), \qquad \mu_k \sim \mathrm{InvGamma}(a_0, b_0),$$

independently over $j$ and $k$, where the gamma law has shape $a$ and rate $a/\mu_k$ and the
hyperparameters are $a_0 = J_0 a + 1$ and $b_0 = \varepsilon (a_0 - 1)$.

The parameter $\theta$ is a pair of Poisson NMF parameters, loadings $L$ and signatures $R$, and the
scales $\mu : K \to \mathbb R$. The definition gives the prior in the form the power posterior
takes it, and that power posterior:

1. the reference measure `ν` on the parameters, the product of Lebesgue measure on the loadings,
   the Dirichlet laws of the signatures (`dirichletMeasure`) and the inverse-gamma laws of the
   scales (`invGammaMeasure`, the law of $1/G$ for $G$ gamma with shape $a_0$ and rate $b_0$);
2. the prior density `π₀` with respect to `ν`, the product over $j$ and $k$ of the gamma densities
   (`gammaPDF`) of the loadings $L_{jk}$ with shape $a$ and rate $a/\mu_k$;
3. for counts $X$ and a power $\xi \in [0, 1]$, the power posterior density
   `powerPosterior ν π₀ Prod.fst X ξ` of the Poisson NMF model with this prior.

Source: [C. Xue et al., *Robust discovery of mutational signatures using power posteriors*
(Methods, Eqs. (3)–(5)) (not read; unverified)][xue2026robust]. -/
noncomputable def compressiveHyperprior (J K : Type*) [Fintype J] [Fintype K] (n : ℕ)
    (α₀ a J₀ ε : ℝ) :
    Measure (Params J K (Fin (n + 1)) × (K → ℝ)) ×
      (Params J K (Fin (n + 1)) × (K → ℝ) → ℝ≥0∞) ×
      ((J → Fin (n + 1) → ℕ) → unitInterval → Params J K (Fin (n + 1)) × (K → ℝ) → ℝ≥0∞) :=
  let a₀ := J₀ * a + 1
  let b₀ := ε * (a₀ - 1)
  let ν : Measure (Params J K (Fin (n + 1)) × (K → ℝ)) :=
    (Measure.comap (fun P : Params J K (Fin (n + 1)) => (P.L, P.R))
      ((volume : Measure (J → K → ℝ)).prod
        (Measure.pi fun _ : K => dirichletMeasure fun _ : Fin (n + 1) => α₀))).prod
      (Measure.pi fun _ : K => invGammaMeasure a₀ b₀)
  let π₀ : Params J K (Fin (n + 1)) × (K → ℝ) → ℝ≥0∞ :=
    fun θ => ∏ j, ∏ k, gammaPDF a (a / θ.2 k) (θ.1.L j k)
  (ν, π₀, fun X ξ => powerPosterior ν π₀ Prod.fst X ξ)

end Domains.Biology.CancerGenomics.CompressiveHyperprior
