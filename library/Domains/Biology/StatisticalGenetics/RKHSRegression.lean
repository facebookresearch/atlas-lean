/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GaussianProcessRegression
public import MathlibExt.Analysis.InnerProductSpace.PositiveDefiniteKernel

/-!
# Definitions for genomic regression in a reproducing kernel Hilbert space

`gaussianMarkerKernel` uses the mean squared difference between marker vectors.
`IsRKHSRegression` describes the random genetic values, errors and phenotypes at a fixed
intercept and fixed variance components. Its kernel argument can be any reproducing kernel;
the Gaussian choice is `k := gaussianMarkerKernel h` with $h>0$.
-/

namespace Domains.Biology.StatisticalGenetics.RKHSRegression

open MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.GaussianProcessRegression (kernelMatrix)
open MathlibExt.Analysis.InnerProductSpace.PositiveDefiniteKernel (IsPosDefKernel)

/-- For real marker vectors $a,b$ of length $p$, the Gaussian kernel at bandwidth $h$ is
$k_h(a,b)=\exp(-h\,\sum_{j=1}^p(a_j-b_j)^2/p)$. The matrix for a sample $x$ is
`kernelMatrix (gaussianMarkerKernel h) x x`. The formula accepts any real $h$; the model
uses $h>0$ and $p>0$. At $p=0$ division by zero gives zero in the exponent.

Source: ATLAS roadmap, RKHS genomic regression, Gaussian kernel. The page cites
[P. Pérez and G. de los Campos, *Genome-Wide Regression and Prediction with the BGLR
Statistical Package* (Genetics, 2014, Eq. (2), Example 4 and the section on Gaussian
processes) (not read; unverified)][perez2014bglr]. -/
public noncomputable abbrev gaussianMarkerKernel {p : ℕ} (h : ℝ) (a b : Fin p → ℝ) : ℝ :=
  Real.exp (-h * ((∑ j, (a j - b j) ^ 2) / (p : ℝ)))

/-- **Bayesian RKHS regression at fixed parameters.** On a probability space with law $P$,
let $x$ consist of $n\ge 2$ distinct real marker vectors of length $p>0$. The kernel $k$
has symmetric positive semidefinite Gram matrices on every finite sample. Write
$K_{ij}=k(x_i,x_j)$. For an intercept $\mu$ and positive variances $s,t$, the measurable
vectors $u$ and $\varepsilon$ are independent with laws $N(0,sK)$ and $N(0,tI)$, respectively.
The phenotype vector is $y=\mu\mathbf 1+u+\varepsilon$ at every outcome.

Source: ATLAS roadmap, RKHS genomic regression, model and sampling assumptions. The page cites
[P. Pérez and G. de los Campos, *Genome-Wide Regression and Prediction with the BGLR
Statistical Package* (Genetics, 2014, Eq. (2), Example 4 and the section on Gaussian
processes) (not read; unverified)][perez2014bglr]. -/
public structure IsRKHSRegression {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (x : Fin n → Fin p → ℝ) (k : (Fin p → ℝ) → (Fin p → ℝ) → ℝ) (μ s t : ℝ)
    (u ε y : Ω → EuclideanSpace ℝ (Fin n)) : Prop where
  /-- The sampling law has total mass one. -/
  probability : IsProbabilityMeasure P
  /-- There are at least two individuals. -/
  sample_size : 2 ≤ n
  /-- Each individual has at least one marker. -/
  marker_count : 0 < p
  /-- Different individuals have different marker vectors. -/
  distinct : Function.Injective x
  /-- Every finite sample gives a positive semidefinite Gram matrix. -/
  kernel : IsPosDefKernel k
  /-- The genetic variance component is positive. -/
  genetic_pos : 0 < s
  /-- The residual variance is positive. -/
  residual_pos : 0 < t
  /-- The genetic values are measurable. -/
  measurable_u : Measurable u
  /-- The errors are measurable. -/
  measurable_ε : Measurable ε
  /-- The genetic values and the errors are independent. -/
  indep : IndepFun u ε P
  /-- The genetic values have a centred Gaussian law with covariance $sK$. -/
  map_u : P.map u = multivariateGaussian 0 (s • kernelMatrix k x x)
  /-- The errors have a centred Gaussian law with covariance $tI$. -/
  map_ε : P.map ε = multivariateGaussian 0 (t • 1)
  /-- The phenotype combines the intercept, genetic value and error. -/
  response : ∀ ω, y ω = WithLp.toLp 2 (fun _ => μ) + u ω + ε ω

end Domains.Biology.StatisticalGenetics.RKHSRegression
