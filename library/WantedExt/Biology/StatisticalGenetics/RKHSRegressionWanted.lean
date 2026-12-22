/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.MixedModel
public import Domains.Biology.StatisticalGenetics.RKHSRegression

/-!
# Targets for Gaussian marker kernels and Bayesian RKHS regression

The kernel targets concern positive semidefiniteness and the limits at the two ends of the
positive bandwidth range. The posterior target concerns the genetic values at the sampled
individuals, for a general reproducing kernel. It uses the fixed-intercept convention of
`MixedModel.condExp_mixedModel`, not an intercept averaged over a prior or estimated from data.

The targets omit the priors on the intercept and variance components, the sampling algorithm
and any representer theorem for predictions away from the sample. They make no claim about
confounding, relative prediction performance or strict positive definiteness. The bandwidth
grid would require conventions for the median of an even number of distances and for whether
the distances used to set the grid are normalised by the marker count.
-/

namespace Domains.Biology.StatisticalGenetics.RKHSRegression

open Filter Matrix MeasureTheory
open scoped Topology
open Cslib.MachineLearning.GaussianProcessRegression (kernelMatrix)
open MathlibExt.Biology.StatisticalGenetics.MixedModel (phenCov)

/-- **Gaussian marker Gram matrix.** For $h>0$, $p>0$ and any finite family of vectors
$x_i\in\mathbb R^p$, the matrix with entries $\exp(-h\|x_i-x_j\|_2^2/p)$ is symmetric
positive semidefinite. This is the kernel condition, including repeated inputs and the empty
family, independent of the sampling restrictions on the regression.

Source: ATLAS roadmap, RKHS genomic regression, reproducing kernel condition and Gaussian
kernel formula. -/
public theorem_wanted kernelMatrix_gaussianMarkerKernel_posSemidef {n p : ℕ} (_hp : 0 < p)
    (x : Fin n → Fin p → ℝ) {h : ℝ} (hh : 0 < h) :
    (kernelMatrix (gaussianMarkerKernel h) x x).PosSemidef

/-- **Small bandwidth.** For $n\ge 2$ distinct vectors $x_i\in\mathbb R^p$ with $p>0$,
the matrix with entries $\exp(-h\|x_i-x_j\|_2^2/p)$ tends to the all-ones matrix as
$h\to 0$ through positive values. The size and distinctness conditions retain the sampling
convention of the regression.

Source: ATLAS roadmap, RKHS genomic regression, small-bandwidth regime. -/
public theorem_wanted tendsto_gaussianMarkerMatrix_zero {n p : ℕ} (_hn : 2 ≤ n) (_hp : 0 < p)
    (x : Fin n → Fin p → ℝ) (_hx : Function.Injective x) :
    Tendsto (fun h => kernelMatrix (gaussianMarkerKernel h) x x) (𝓝[>] 0)
      (𝓝 (Matrix.of fun _ _ => (1 : ℝ)))

/-- **Large bandwidth.** For $n\ge 2$ distinct vectors $x_i\in\mathbb R^p$ with $p>0$,
the matrix with entries $\exp(-h\|x_i-x_j\|_2^2/p)$ tends to the identity matrix as
$h\to+\infty$: each off-diagonal entry tends to zero and each diagonal entry tends to one.
The lower bound on $n$ retains the sampling convention of the regression.

Source: ATLAS roadmap, RKHS genomic regression, large-bandwidth regime. -/
public theorem_wanted tendsto_gaussianMarkerMatrix_atTop {n p : ℕ} (_hn : 2 ≤ n) (hp : 0 < p)
    (x : Fin n → Fin p → ℝ) (hx : Function.Injective x) :
    Tendsto (fun h => kernelMatrix (gaussianMarkerKernel h) x x) atTop (𝓝 1)

/-- **Conditional mean of genetic values.** Take $n\ge 2$ distinct marker vectors in
$\mathbb R^p$, $p>0$, and a kernel $k$ with symmetric positive semidefinite Gram matrices.
Write $K_{ij}=k(x_i,x_j)$. Under a probability law $P$, let the measurable vectors $u$ and
$\varepsilon$ be independent with laws $N(0,sK)$ and $N(0,tI)$. For fixed $\mu$ and fixed
$s,t>0$, set $y=\mu\mathbf 1+u+\varepsilon$. With $V=sK+tI$ the phenotypic covariance for
identity incidence, the BLUP formula is $E_P[u\mid y]=sK V^{-1}(y-\mu\mathbf 1)$ almost surely.

Source: ATLAS roadmap, RKHS genomic regression, posterior mean in the expansion, with the
fixed effects interpreted as in the conditional mixed-model law. -/
public theorem_wanted condExp_rkhsRegression {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n p : ℕ} {x : Fin n → Fin p → ℝ} {k : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} {μ s t : ℝ}
    {u ε y : Ω → EuclideanSpace ℝ (Fin n)} (model : IsRKHSRegression P x k μ s t u ε y) :
    let G := s • kernelMatrix k x x
    P[u | MeasurableSpace.comap y inferInstance] =ᵐ[P]
      fun ω => toEuclideanLin (G * (phenCov 1 G (t • 1))⁻¹) (y ω - WithLp.toLp 2 (fun _ => μ))

end Domains.Biology.StatisticalGenetics.RKHSRegression
