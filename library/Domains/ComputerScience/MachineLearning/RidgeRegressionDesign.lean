/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Omics.ConfoundedGLMSample
public import MathlibExt.Probability.Statistics.CovarianceMatrix
public import MathlibExt.Probability.Statistics.PCA

/-!
# Sub-Gaussian design and noise for overparameterized ridge regression

The random design of overparameterized ridge regression: the rows of an $n \times p$ design matrix
are independent copies of a centered random vector whose covariance is diagonal with decreasing
eigenvalues, the whitened rows are sub-Gaussian, and the responses add independent centered noise
of finite variance to a linear signal.

## Main definition

* `Domains.ComputerScience.MachineLearning.RidgeRegression.IsSubGaussianDesignAndNoise`

## References

* As credited on the repository page
  `graph/roadmap/ComputerScience/machine-learning/supervised-learning/`
  `effective-ranks-and-benign-overfitting/double-descent-and-overparameterized-regression/`
  `ridge-design-and-noise.md`:
  [A. Tsigler and P. L. Bartlett, *Benign overfitting in ridge regression*][tsigler2023benign]
  (§§2.1–2.2, pp. 3–4, (1); §3.3, p. 9; Appendix A.1–A.3, p. 32; Appendix G.1–G.2, p. 54)
  (not read; unverified)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open MathlibExt.Probability.Finance.PortfolioVariance MathlibExt.Probability.Statistics.PCA
  Domains.Biology.Omics.ConfoundedGLM

namespace Domains.ComputerScience.MachineLearning.RidgeRegression

/-- **Sub-Gaussian design and noise for overparameterized ridge regression.** Let $1 \le n < p$
be integers. The rows of $X \in \mathbb R^{n\times p}$ are independent copies of $x^\top$, where
$x$ is a centered random vector in $\mathbb R^p$. In an orthonormal eigenbasis its covariance is

$$
\Sigma=\mathbb E[xx^\top]=\operatorname{diag}(\lambda_1,\ldots,\lambda_p),
\qquad \lambda_1\ge\cdots\ge\lambda_p\ge 0.
$$

Let $q$ count the positive eigenvalues. On these coordinates the whitened design $Z$ has columns
$Z_{\cdot i}=X_{\cdot i}/\sqrt{\lambda_i}$ for $1\le i\le q$. Its rows are independent copies of
$z^\top$, with $\mathbb E z=0$, $\mathbb E[zz^\top]=I_q$ and, for a constant $\sigma_x>0$,

$$
\inf\{t>0:\mathbb E\exp(\langle u,z\rangle^2/t^2)\le 2\}\le\sigma_x
\qquad\text{for every unit vector }u\in\mathbb R^q.
$$

Zero padding contributes zero columns to $X$; no inverse is taken on those coordinates. The
coordinates within a row need not be independent.

For a fixed $\theta^*\in\mathbb R^p$ the observations are $y=X\theta^*+\varepsilon$. The noise
vector $\varepsilon\in\mathbb R^n$ is independent of $X$ and has independent, identically
distributed centered entries of finite variance $v_\varepsilon^2$.

In the definition below, the random objects live on a probability space $(\Omega, \mu)$, and
$x$, $X$, $\varepsilon$ and $y$ are functions of the sample point. The covariance is
`covMatrix`, with finite second moments, and the eigenvalues $\lambda_1 \ge \cdots \ge \lambda_p$
are `orderedEigenvalues` of the covariance, which the coordinates make diagonal. As the
eigenvalues decrease, the positive ones are the first $q$ coordinates, on which $z$ and $Z$ are
built, and no inverse is taken on the remaining coordinates; a centered coordinate of variance
zero vanishes almost surely, so the zero padding needs no further condition. The bound on the
infimum is the
statement that $\mathbb E\exp(\langle u,z\rangle^2/\sigma_x^2)\le 2$ for every unit vector $u$,
which is `IsSubGaussianVector` with parameter $\sigma_x$. The hypotheses $1 \le n$ and $n < p$
are the page's assumptions; the definition does not use them.

Source: as defined on the repository page
`graph/roadmap/ComputerScience/machine-learning/supervised-learning/`
`effective-ranks-and-benign-overfitting/double-descent-and-overparameterized-regression/`
`ridge-design-and-noise.md`, which credits [A. Tsigler and P. L. Bartlett, *Benign overfitting in
ridge regression*][tsigler2023benign] (§§2.1–2.2, pp. 3–4, (1); §3.3, p. 9 (zero padding and
coordinate dependence); Appendix A.1–A.3, p. 32 (norm and whitening); Appendix G.1–G.2, p. 54
(independence of noise and design)) (not read; unverified). -/
@[nolint unusedArguments]
def IsSubGaussianDesignAndNoise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n p : ℕ}
    (_hn : 1 ≤ n) (_hnp : n < p) (x : Ω → Fin p → ℝ) (X : Ω → Matrix (Fin n) (Fin p) ℝ)
    (θstar : Fin p → ℝ) (ε y : Ω → Fin n → ℝ) (σx vε : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
    -- The rows of `X` are independent copies of the centered vector `x`.
    iIndepFun (fun k ω ↦ X ω k) μ ∧ (∀ k, IdentDistrib (fun ω ↦ X ω k) x μ μ) ∧
    (∀ j, MemLp (fun ω ↦ x ω j) 2 μ) ∧ (∀ j, ∫ ω, x ω j ∂μ = 0) ∧
    -- Its covariance is diagonal with the ordered eigenvalues, which are nonnegative.
    (∃ hS : (covMatrix μ fun j ω ↦ x ω j).IsHermitian,
      covMatrix μ (fun j ω ↦ x ω j) = diagonal (orderedEigenvalues hS) ∧
      (∀ j, 0 ≤ orderedEigenvalues hS j) ∧
      -- The whitened vector and design on the `q` positive eigenvalues.
      let q := (Finset.univ.filter fun j ↦ 0 < orderedEigenvalues hS j).card
      have hq : q ≤ p := (Finset.card_filter_le _ _).trans (Finset.card_fin p).le
      let z : Ω → Fin q → ℝ := fun ω i ↦
        x ω (Fin.castLE hq i) / Real.sqrt (orderedEigenvalues hS (Fin.castLE hq i))
      let Z : Ω → Matrix (Fin n) (Fin q) ℝ := fun ω k i ↦
        X ω k (Fin.castLE hq i) / Real.sqrt (orderedEigenvalues hS (Fin.castLE hq i))
      iIndepFun (fun k ω ↦ Z ω k) μ ∧ (∀ k, IdentDistrib (fun ω ↦ Z ω k) z μ μ) ∧
        (∀ i, ∫ ω, z ω i ∂μ = 0) ∧
        (∀ i i', ∫ ω, z ω i * z ω i' ∂μ = if i = i' then 1 else 0) ∧
        IsSubGaussianVector μ z σx) ∧
    -- The observations and the noise.
    (∀ ω, y ω = X ω *ᵥ θstar + ε ω) ∧
    IndepFun X ε μ ∧ iIndepFun (fun k ω ↦ ε ω k) μ ∧
    (∀ k k', IdentDistrib (fun ω ↦ ε ω k) (fun ω ↦ ε ω k') μ μ) ∧
    (∀ k, ∫ ω, ε ω k ∂μ = 0) ∧ (∀ k, MemLp (fun ω ↦ ε ω k) 2 μ) ∧
    ∀ k, variance (fun ω ↦ ε ω k) μ = vε ^ 2

end Domains.ComputerScience.MachineLearning.RidgeRegression
