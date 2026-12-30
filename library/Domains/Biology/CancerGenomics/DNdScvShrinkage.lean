/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PoissonDNdS
public import Domains.Biology.Omics.HierarchicalCount

/-!
# Gamma–Poisson shrinkage of the gene mutation rate in dNdScv

## Main definitions

* `priorParams`: the shape and rate of the gamma prior of a gene's expected synonymous count.
* `jointLik`: the joint likelihood of a gene's expected synonymous count, the product of its
  Poisson likelihood and its gamma prior density.
* `rateEstimate`: the dNdScv estimate of a gene's expected synonymous count.
* `densityEstimate`: the corresponding estimate of the gene's substitution density.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.DNdScvShrinkage

open MathlibExt.Biology.Omics.HierarchicalCount ProbabilityTheory
open Domains.Biology.CancerGenomics.PoissonDNdS

/-- **Gamma prior of a gene's expected synonymous count in dNdScv.** In the dNdScv background
model the synonymous count $n_{s,j}$ of gene $j$ is Poisson with mean $\lambda_j$, and
$\lambda_j$ has a gamma prior of shape $\alpha$ and rate $\beta_j$ (the hierarchy of
`MathlibExt.Biology.Omics.HierarchicalCount.marginalLik` with exposure $1$). A negative binomial
regression of the synonymous counts on gene-level covariates, with offset $\log E_{s,j}$, gives
gene $j$ the prediction $\mu_j$ and the overdispersion $\theta$; then

$$\alpha = \theta, \qquad \beta_j = \frac{\theta}{\mu_j}.$$

The value is the pair $(\alpha, \beta_j)$.

Reading a quotient whose denominator vanishes as $0$ is introduced here; it differs from the page's
formula only where that formula is undefined, at $\mu_j = 0$. The page takes $\mu_j$ and $\theta$
from the fitted regression; the definition takes any real values.

Source: as defined on the repository page `graph/roadmap/Biology/cancer-genomics/`
`saturation-power-for-cancer-gene-discovery/dn-ds-of-somatic-mutations/`
`gamma-poisson-shrinkage-of-the-gene-mutation-rate-in-dndscv.md`, which credits
[I. Martincorena, K. M. Raine, M. Gerstung et al., *Universal Patterns of Selection in Cancer and
Somatic Tissues* (STAR Methods, subsection "Modeling variable mutation rates across genes:
dNdScv")][martincorena2017universal] (not read; unverified).
-/
noncomputable def priorParams (μ θ : ℝ) : ℝ × ℝ := (θ, θ / μ)

/-- **Joint likelihood of a gene's expected synonymous count in dNdScv.** For gene $j$ with
synonymous count $n_{s,j}$ and a gamma prior of shape $\alpha$ and rate $\beta_j$, the joint
likelihood of the gene's expected synonymous count $x = t_j \sum_i r_i L_{i,s,j}$, where $t_j$ is
the gene's substitution density, is the product of the Poisson likelihood of $n_{s,j}$ at mean $x$
and the gamma density at $x$:

$$L(x) = \frac{e^{-x} x^{n_{s,j}}}{n_{s,j}!} \cdot \frac{\beta_j^{\alpha}}{\Gamma(\alpha)}\,
x^{\alpha - 1} e^{-\beta_j x} \quad (x \ge 0), \qquad L(x) = 0 \quad (x < 0).$$

Taking the expected synonymous count $x$ as the variable, instead of the density $t_j$, is
introduced here; for $\sum_i r_i L_{i,s,j} > 0$ the two differ by that positive factor. The page
takes $\alpha > 0$ and $\beta_j > 0$; the definition does not require them.

Source: as defined on the repository page `graph/roadmap/Biology/cancer-genomics/`
`saturation-power-for-cancer-gene-discovery/dn-ds-of-somatic-mutations/`
`gamma-poisson-shrinkage-of-the-gene-mutation-rate-in-dndscv.md`, which credits
[I. Martincorena, K. M. Raine, M. Gerstung et al., *Universal Patterns of Selection in Cancer and
Somatic Tissues* (STAR Methods, subsection "Modeling variable mutation rates across genes:
dNdScv")][martincorena2017universal] (not read; unverified).
-/
noncomputable def jointLik (α β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  poissonExposureLik 1 n x * gammaPDFReal α β x

/-- **dNdScv estimate of a gene's expected synonymous count.** For gene $j$ with synonymous count
$n_{s,j}$ and a gamma prior of shape $\alpha$ and rate $\beta_j$, the estimate of the gene's
expected synonymous count is

$$\widehat{E'_{s,j}} = \frac{n_{s,j} + \alpha - 1}{1 + \beta_j} \quad \text{when } n_{s,j} + \alpha
\ge 1, \qquad \widehat{E'_{s,j}} = 0 \quad \text{when } n_{s,j} + \alpha < 1.$$

Reading a quotient whose denominator vanishes as $0$ is introduced here; it differs from the page's
formula only where that formula is undefined, at $\beta_j = -1$. The page takes $\alpha > 0$ and
$\beta_j > 0$; the definition does not require them.

Source: as defined on the repository page `graph/roadmap/Biology/cancer-genomics/`
`saturation-power-for-cancer-gene-discovery/dn-ds-of-somatic-mutations/`
`gamma-poisson-shrinkage-of-the-gene-mutation-rate-in-dndscv.md`, which credits
[I. Martincorena, K. M. Raine, M. Gerstung et al., *Universal Patterns of Selection in Cancer and
Somatic Tissues* (STAR Methods, subsection "Modeling variable mutation rates across genes:
dNdScv")][martincorena2017universal] (not read; unverified).
-/
noncomputable def rateEstimate (α β : ℝ) (n : ℕ) : ℝ :=
  if 1 ≤ n + α then (n + α - 1) / (1 + β) else 0

/-- **dNdScv estimate of a gene's substitution density.** In the Poisson dN/dS model, let the
relative substitution rates $r_i$ of the classes be shared across genes (the parameters with given
rates of `Domains.Biology.CancerGenomics.PoissonDNdS.withRates`), and let gene $j$ have
$L_{i,s,j}$ synonymous sites in class $i$. The estimate $\hat t_j$ of the gene's own substitution
density is the one whose expected synonymous count is the dNdScv estimate:

$$\hat t_j \sum_i r_i L_{i,s,j} = \widehat{E'_{s,j}}, \qquad \text{that is} \qquad
\hat t_j = \frac{\widehat{E'_{s,j}}}{\sum_i r_i L_{i,s,j}}.$$

Reading a quotient whose denominator vanishes as $0$ is introduced here; it differs from the page's
formula only where that formula is undefined, at $\sum_i r_i L_{i,s,j} = 0$. The page takes
positive relative rates, $\alpha > 0$ and $\beta_j > 0$; the definition does not require them.

Source: as defined on the repository page `graph/roadmap/Biology/cancer-genomics/`
`saturation-power-for-cancer-gene-discovery/dn-ds-of-somatic-mutations/`
`gamma-poisson-shrinkage-of-the-gene-mutation-rate-in-dndscv.md`, which credits
[I. Martincorena, K. M. Raine, M. Gerstung et al., *Universal Patterns of Selection in Cancer and
Somatic Tissues* (STAR Methods, subsection "Modeling variable mutation rates across genes:
dNdScv")][martincorena2017universal] (not read; unverified).
-/
noncomputable def densityEstimate {ι : Type*} [Fintype ι] (r : ι → ℝ) (L : ι × Impact → ℕ)
    (α β : ℝ) (n : ℕ) : ℝ :=
  rateEstimate α β n / ∑ i, r i * L (i, .synonymous)

end Domains.Biology.CancerGenomics.DNdScvShrinkage
