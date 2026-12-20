/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import MathlibExt.Probability.Statistics.EstimationRisk
public import MathlibExt.Probability.Statistics.LinearModel.Sampling

/-!
# Corrected population correction in genome-wide association studies

The tested variant enters the regression but not the principal component analysis.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics

open Matrix MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics
open MathlibExt.Probability.Statistics.LinearModel

/-- **Bias and variance of corrected population correction (CPC).** On a probability space let
$Y=X\beta+\varepsilon$, where $X$ is a fixed real matrix with $n$ rows and $p+1$ columns,
each of sum zero and Euclidean norm one, $\beta\in\mathbb R^{p+1}$ is fixed and
$\varepsilon\sim N(0,\sigma^2 I_n)$ for real $\sigma$. Write $x$ for the first column and
$X_{(-1)}=U\operatorname{diag}(s)V^\top$ for the compact SVD after deleting it: $U,V$ have
$r$ orthonormal columns each, where $r$ is the rank of $X_{(-1)}$, and the singular values
are strictly decreasing and positive. Set
$\gamma=\operatorname{diag}(s)V^\top\beta_{(-1)}$, dropping the first coefficient as well.

For $0\le k\le r$, let $A=U_{1:k}$ and assume $D=x^\top x-\|x^\top A\|_2^2>0$.
Let $\hat\alpha$ be the coefficient of $x$ in the ordinary least-squares fit of $Y$ on
$[x,A]$ without an intercept. Then its bias $\mathbb E[\hat\alpha]-\beta_1$ is
$\sum_{j=k+1}^r (x^\top U_{\cdot j})\gamma_j/D$, and its variance is $\sigma^2/D$.
The sum is zero when $k=r$; when $k=0$ the fit uses only $x$.

Source: [The Tien Mai and Pierre Alquier, *Understanding the population structure correction
regression* (§§2.1, 2.3–2.4, Theorem 1, §3.2 and Appendix A.1, (9))][MaiAlquier2021CPC]. -/
theorem_wanted cpc_bias_variance {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    {n p r k : ℕ} (X : Matrix (Fin n) (Fin (p + 1)) ℝ) (β : Fin (p + 1) → ℝ)
    (σ : ℝ) (ε : Ω → EuclideanSpace ℝ (Fin n))
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) μ)
    (U : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin p) (Fin r) ℝ) (s : Fin r → ℝ)
    (hk : k ≤ r) :
    (∀ j, ∑ i, X i j = 0) → (∀ j, X.col j ⬝ᵥ X.col j = 1) →
    Uᵀ * U = 1 → Vᵀ * V = 1 → StrictAnti s → (∀ j, 0 < s j) →
    X.submatrix id Fin.succ = U * diagonal s * Vᵀ →
    let x := X.col 0
    let A := U.submatrix id (Fin.castLE hk)
    let D := x ⬝ᵥ x - (x ᵥ* A) ⬝ᵥ (x ᵥ* A)
    0 < D →
    let γ := (diagonal s * Vᵀ) *ᵥ (β ∘ Fin.succ)
    let Z : Matrix (Fin n) (Fin (k + 1)) ℝ := Matrix.of fun i => Fin.cons (x i) (A i)
    let Y := fun ω => WithLp.toLp 2 (X *ᵥ β) + ε ω
    let αhat := fun ω => olsEstimator Z (Y ω).ofLp 0
    have hα : Integrable αhat (μ : Measure Ω) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))).integrable_comp <|
        (olsMatrix Z).toEuclideanLin.toContinuousLinearMap.integrable_comp <|
          (integrable_const (WithLp.toLp 2 (X *ᵥ β))).add hε.hasGaussianLaw.integrable
    EstimationRisk.bias αhat μ (β 0) hα =
      (∑ j : Fin r with k ≤ j.val, (x ⬝ᵥ U.col j) * γ j) / D ∧
    variance αhat μ = σ ^ 2 / D

end WantedExt.Biology.StatisticalGenetics
