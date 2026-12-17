/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.Statistics.LinearModel.Sampling

/-!
# The additive-and-dominance genomic BLUP model

The genotype means `g ∈ ℝⁿ` of `n` individuals, genotyped at `m` markers, are modelled as
`g = Q δ + u + w + ε` with fixed covariate effects `Q δ`, additive genetic values
`u ∼ N(0, G σ_u²)`, dominance genetic values `w ∼ N(0, D σ_w²)` and errors `ε ∼ N(0, I σ_ε²)`,
independent, where `G = X Xᵀ / m` and `D = Z Zᵀ / m` are built from the matrix `X` of minor-allele
counts and the matrix `Z` of heterozygosity indicators. Setting `σ_w² = 0` gives GBLUP.
Partitioning the markers into annotation bins replaces `G σ_u²` by `∑ₖ Gₖ σₖ²` and `D σ_w²` by
`∑ₗ Dₗ σₗ²`, with the kernels `Gₖ` and `Dₗ` of the markers in each bin.

## Main definitions

* `heterozygosity`: the heterozygosity indicators `Zᵢⱼ = 1` if `Xᵢⱼ = 1`, else `0`.
* `relationshipKernel`: the kernel `Y_s Y_sᵀ / |s|` of the markers in a set `s`; it is `G` or `D`
  for all markers, and `Gₖ` or `Dₗ` for a bin.
* `IsDGBLUPModel`: the model, with annotation bins; one bin of each kind is the dominance GBLUP
  model itself.
* `additiveProportion`, `dominanceProportion`: the proportions of variance explained by the
  additive and the dominance marker effects.

## Implementation notes

The covariate-adjusted kernels `G̃ = (I - H) G (I - H)` and `D̃ = (I - H) D (I - H)`, with
`H = Q (Qᵀ Q)⁻¹ Qᵀ`, are written with the residual-maker matrix `residualMatrix Q = I - H` of
the linear-model library. `H` is the projection onto the column space of `Q` when `Q` has full
column rank; otherwise `Qᵀ Q` is singular, its inverse is taken to be `0`, and `H = 0`. Bins are
given by a map sending each marker to its bin, so that they partition the markers. The variance
components are written `varA`, `varD` and `varE` for `σ²`; the model asks that they be
nonnegative. The marker-model form of the model and its Gaussian law are checked in the test
file, through the mixed-model response law of `Domains.Biology.StatisticalGenetics.MixedModel`.

## References

* G. P. Ramstein, S. J. Larsson, J. P. Cook et al., "Dominance effects and functional enrichments
  improve prediction of agronomic traits in hybrid maize", Genetics 215(1) (2020), 215–230,
  https://doi.org/10.1534/genetics.120.303025, read in its PubMed Central copy, PMC7198274,
  https://pmc.ncbi.nlm.nih.gov/articles/PMC7198274/: Materials and Methods, "Genotypic data"
  (the matrices `X` and `Z`, and the principal components `P`), "Genomic models" (the covariates
  `Q = [1 P]`, the GBLUP model, the dominance GBLUP model (1) and the functional enrichment
  model (3)) and "Variance partition and SNP enrichment" (the proportions of variance explained).
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.DominanceGBLUPModel

open Matrix MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics.LinearModel

variable {n m c : ℕ}

/-- The **heterozygosity indicators** of a matrix `X` of minor-allele counts: $Z_{ij} = 1$ when
$X_{ij} = 1$, the individual $i$ being heterozygous at the marker $j$, and $Z_{ij} = 0$ otherwise.

Source: G. P. Ramstein, S. J. Larsson, J. P. Cook et al., "Dominance effects and functional
enrichments improve prediction of agronomic traits in hybrid maize", Genetics 215(1) (2020),
215–230, https://doi.org/10.1534/genetics.120.303025; in its PubMed Central copy, PMC7198274,
Materials and Methods, "Genotypic data". -/
noncomputable def heterozygosity {ι : Type*} (X : Matrix (Fin n) ι ℝ) : Matrix (Fin n) ι ℝ :=
  Matrix.of fun i j => if X i j = 1 then 1 else 0

/-- The **genomic relationship kernel** of the markers in a finite set $s$: the $n \times n$
matrix $Y_s Y_s^\top / |s|$, whose $(i, i')$ entry is $\sum_{j \in s} Y_{ij} Y_{i'j} / |s|$, with
$Y_s$ the columns of $Y$ at the markers in $s$. For all $m$ markers it is the additive kernel
$G = X X^\top / m$ of the minor-allele counts $X$, or the dominance kernel $D = Z Z^\top / m$ of
the heterozygosity indicators $Z$; for the markers of an annotation bin it is the bin's kernel
$G_k = X_k X_k^\top / m_k$ or $D_l = Z_l Z_l^\top / m_l$. For all markers it is also the genetic
relationship matrix `GREML.grm` of $Y$.

Source: G. P. Ramstein, S. J. Larsson, J. P. Cook et al., "Dominance effects and functional
enrichments improve prediction of agronomic traits in hybrid maize", Genetics 215(1) (2020),
215–230, https://doi.org/10.1534/genetics.120.303025; in its PubMed Central copy, PMC7198274,
Materials and Methods, "Genomic models", models (1) and (3). -/
noncomputable def relationshipKernel {ι : Type*} (Y : Matrix (Fin n) ι ℝ) (s : Finset ι) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i i' => (∑ j ∈ s, Y i j * Y i' j) / s.card

/-- **Additive-and-dominance genomic BLUP model (DGBLUP)** (Ramstein et al. 2020). Let $g$ be the
vector of genotype means of $n$ individuals, $Q$ an $n \times c$ matrix of fixed covariates
containing the intercept column, $X \in \{0, 1, 2\}^{n \times m}$ the noncentered matrix of
minor-allele counts at $m$ markers and $Z$ its heterozygosity indicators. Each marker lies in one
additive bin `binA j` and in one dominance bin `binD j`, with variance components
$\sigma_k^2 \ge 0$ (`varA k`) and $\sigma_l^2 \ge 0$ (`varD l`), and $\sigma_\varepsilon^2 \ge 0$
(`varE`). The random vectors $g, u, w, \varepsilon$ follow the model when

$$g = Q\delta + u + w + \varepsilon,\qquad u \sim N\Big(0, \sum_k G_k\sigma_k^2\Big),\quad
w \sim N\Big(0, \sum_l D_l\sigma_l^2\Big),\quad \varepsilon \sim N(0, I\sigma_\varepsilon^2),$$

with $u$, $w$ and $\varepsilon$ independent, where $G_k = X_k X_k^\top / m_k$ and
$D_l = Z_l Z_l^\top / m_l$ are the kernels of the markers in the bins. With one bin of each kind,
these are the dominance GBLUP model

$$g = Q\delta + u + w + \varepsilon,\qquad u \sim N(0, G\sigma_u^2),\quad w \sim N(0, D\sigma_w^2),
\quad \varepsilon \sim N(0, I\sigma_\varepsilon^2),\qquad G = X X^\top / m,\quad D = Z Z^\top / m,$$

and setting $\sigma_w^2 = 0$ gives GBLUP.

Source: G. P. Ramstein, S. J. Larsson, J. P. Cook et al., "Dominance effects and functional
enrichments improve prediction of agronomic traits in hybrid maize", Genetics 215(1) (2020),
215–230, https://doi.org/10.1534/genetics.120.303025; in its PubMed Central copy, PMC7198274,
Materials and Methods, "Genomic models": the GBLUP model, the dominance GBLUP model (1) and the
functional enrichment model (3). -/
structure IsDGBLUPModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {κ ι : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (Q : Matrix (Fin n) (Fin c) ℝ) (X : Matrix (Fin n) (Fin m) ℝ) (binA : Fin m → κ)
    (binD : Fin m → ι) (δ : EuclideanSpace ℝ (Fin c)) (varA : κ → ℝ) (varD : ι → ℝ)
    (varE : ℝ) (g u w ε : Ω → EuclideanSpace ℝ (Fin n)) : Prop where
  -- The minor-allele counts are `0`, `1` or `2`.
  allele_counts : ∀ i j, X i j = 0 ∨ X i j = 1 ∨ X i j = 2
  -- The covariates contain the intercept column.
  intercept : ∃ k, ∀ i, Q i k = 1
  -- The variance components are nonnegative.
  varA_nonneg : ∀ k, 0 ≤ varA k
  varD_nonneg : ∀ l, 0 ≤ varD l
  varE_nonneg : 0 ≤ varE
  -- The genotype means are the fixed effects plus the additive and dominance values and errors.
  eq_add : ∀ ω, g ω = toEuclideanLin Q δ + u ω + w ω + ε ω
  measurable_u : Measurable u
  measurable_w : Measurable w
  measurable_ε : Measurable ε
  -- The additive and dominance values and the errors are independent.
  indep : iIndepFun ![u, w, ε] P
  map_u : P.map u = multivariateGaussian 0 (∑ k, varA k • relationshipKernel X {j | binA j = k})
  map_w : P.map w =
    multivariateGaussian 0 (∑ l, varD l • relationshipKernel (heterozygosity X) {j | binD j = l})
  map_ε : P.map ε = multivariateGaussian 0 (varE • 1)

/-- The **proportion of variance explained by the additive marker effects** in the dominance
GBLUP model. With $H = Q(Q^\top Q)^{-1}Q^\top$, the projection onto the column space of the
covariates $Q$ when $Q$ has full column rank ($H = 0$ otherwise, the inverse of a singular matrix
being taken to be $0$), and the covariate-adjusted kernels $\tilde G = (I - H) G (I - H)$ and
$\tilde D = (I - H) D (I - H)$ of $G = X X^\top / m$ and $D = Z Z^\top / m$, it is

$$\frac1n\sum_{i=1}^n \frac{\tilde G_{ii}\sigma_u^2}
{\tilde G_{ii}\sigma_u^2 + \tilde D_{ii}\sigma_w^2 + \sigma_\varepsilon^2}.$$

Source: G. P. Ramstein, S. J. Larsson, J. P. Cook et al., "Dominance effects and functional
enrichments improve prediction of agronomic traits in hybrid maize", Genetics 215(1) (2020),
215–230, https://doi.org/10.1534/genetics.120.303025; in its PubMed Central copy, PMC7198274,
Materials and Methods, "Variance partition and SNP enrichment". -/
noncomputable def additiveProportion (Q : Matrix (Fin n) (Fin c) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (varU varW varE : ℝ) : ℝ :=
  let G := residualMatrix Q * relationshipKernel X Finset.univ * residualMatrix Q
  let D := residualMatrix Q * relationshipKernel (heterozygosity X) Finset.univ * residualMatrix Q
  (∑ i, G i i * varU / (G i i * varU + D i i * varW + varE)) / n

/-- The **proportion of variance explained by the dominance marker effects** in the dominance
GBLUP model. With $H = Q(Q^\top Q)^{-1}Q^\top$, the projection onto the column space of the
covariates $Q$ when $Q$ has full column rank ($H = 0$ otherwise, the inverse of a singular matrix
being taken to be $0$), and the covariate-adjusted kernels $\tilde G = (I - H) G (I - H)$ and
$\tilde D = (I - H) D (I - H)$ of $G = X X^\top / m$ and $D = Z Z^\top / m$, it is

$$\frac1n\sum_{i=1}^n \frac{\tilde D_{ii}\sigma_w^2}
{\tilde G_{ii}\sigma_u^2 + \tilde D_{ii}\sigma_w^2 + \sigma_\varepsilon^2}.$$

Source: G. P. Ramstein, S. J. Larsson, J. P. Cook et al., "Dominance effects and functional
enrichments improve prediction of agronomic traits in hybrid maize", Genetics 215(1) (2020),
215–230, https://doi.org/10.1534/genetics.120.303025; in its PubMed Central copy, PMC7198274,
Materials and Methods, "Variance partition and SNP enrichment". -/
noncomputable def dominanceProportion (Q : Matrix (Fin n) (Fin c) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (varU varW varE : ℝ) : ℝ :=
  let G := residualMatrix Q * relationshipKernel X Finset.univ * residualMatrix Q
  let D := residualMatrix Q * relationshipKernel (heterozygosity X) Finset.univ * residualMatrix Q
  (∑ i, D i i * varW / (G i i * varU + D i i * varW + varE)) / n

end Domains.Biology.StatisticalGenetics.DominanceGBLUPModel
