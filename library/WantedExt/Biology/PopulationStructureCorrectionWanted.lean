/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.EstimationRisk
public import MathlibExt.Probability.Statistics.LinearModel.Sampling

namespace WantedExt.Biology.PopulationStructureCorrectionWanted

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.EstimationRisk
open MathlibExt.Probability.Statistics.LinearModel

/-- **Bias and variance of population structure correction in GWAS.** Let $X$ be a fixed
genotype matrix with $p\ge 1$ columns, each of sum zero and Euclidean norm one. Write $x$ for
its first column, and write $X_{(-1)}$ and $\beta_{(-1)}$ for the remaining columns and
coefficients. For fixed $\beta\in\mathbb R^p$ and $\sigma\in\mathbb R$, let $\mu$ be the law
of the response $Y$, with $Y-X\beta\sim N(0,\sigma^2 I_n)$.

Take any compact singular value decomposition $X=\bar U\bar\Sigma\bar V^\top$ of the full
matrix. Its rank is $\bar r$, its left and right singular vectors are orthonormal, and its
singular values are positive and nonincreasing. Put $\bar\gamma=\bar\Sigma\bar V^\top\beta$.
For $0\le k\le\bar r$, let $K=\bar U_{1:k}$, $P=KK^\top$, $D=x^\top(I-P)x$,
$q=\|K^\top x\|^2$, and $t=\sum_{j=k+1}^{\bar r}\bar U_{\cdot j}\bar\gamma_j$.

Suppose $D>0$, so the tested column is not in the span of the retained singular vectors.
Then $k<\bar r$ and $D=x^\top x-q$. The coefficient $\hat{\bar\alpha}$ of $x$ in the
least-squares fit of $Y$ on $[x,K]$ without an intercept has finite second moment. Its bias
$\mathbb E_\mu[\hat{\bar\alpha}]-\beta_1$ equals both
$\frac{x^\top(t-x\beta_1)+\beta_1q}{x^\top x-q}$ and
$\frac{x^\top(I-P)X_{(-1)}\beta_{(-1)}}{D}$, and its variance is
$\frac{\sigma^2}{x^\top x-q}$.

Source: The Tien Mai and Pierre Alquier, *Understanding the population structure correction
regression*, arXiv:2108.05655v1 (2021), Appendix A.2, p. 15; ICSTA 2022, paper 114,
DOI 10.11159/icsta22.114. -/
theorem_wanted bias_variance_populationStructureCorrection
    (n pRest r k : ℕ)
    (X : Matrix (Fin n) (Fin (pRest + 1)) ℝ)
    (_hcenter : ∀ j, (∑ i, X i j) = 0)
    (_hunit : ∀ j, (∑ i, (X i j) ^ 2) = 1)
    (β : Fin (pRest + 1) → ℝ) (σ : ℝ)
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (_hnoise : HasLaw
      (fun y : EuclideanSpace ℝ (Fin n) => y - WithLp.toLp 2 (X *ᵥ β))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)))
      (μ : Measure (EuclideanSpace ℝ (Fin n))))
    (U : Matrix (Fin n) (Fin r) ℝ)
    (s : Fin r → ℝ)
    (V : Matrix (Fin (pRest + 1)) (Fin r) ℝ)
    (_hrank : X.rank = r)
    (_hU : Uᵀ * U = 1) (_hV : Vᵀ * V = 1)
    (_hpos : ∀ j, 0 < s j) (_horder : Antitone s)
    (_hsvd : X = U * Matrix.diagonal s * Vᵀ)
    (hk : k ≤ r) :
    let x : Fin n → ℝ := fun i => X i 0
    let Xminus : Matrix (Fin n) (Fin pRest) ℝ := fun i j => X i j.succ
    let βminus : Fin pRest → ℝ := fun j => β j.succ
    let γ : Fin r → ℝ := (Matrix.diagonal s * Vᵀ) *ᵥ β
    let K : Matrix (Fin n) (Fin k) ℝ := fun i j => U i (Fin.castLE hk j)
    let P := K * Kᵀ
    let R : Matrix (Fin n) (Fin n) ℝ := 1 - P
    let D := x ⬝ᵥ (R *ᵥ x)
    let q := ∑ j : Fin k, ((Kᵀ *ᵥ x) j) ^ 2
    let d := (x ⬝ᵥ x) - q
    let tailSignal : Fin n → ℝ := fun i =>
      ∑ j : Fin r, if k ≤ j.val then U i j * γ j else 0
    let A : Matrix (Fin n) (Option (Fin k)) ℝ := fun i c =>
      match c with
      | none => x i
      | some j => K i j
    let W : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
      olsEstimator A (fun i => y i) none
    ∀ (_hD : 0 < D),
      k < r ∧ D = d ∧
        ∃ hW : MemLp W 2 (μ : Measure (EuclideanSpace ℝ (Fin n))),
          let b := bias W μ (β 0) (hW.integrable one_le_two)
          b = ((x ⬝ᵥ (tailSignal - (β 0) • x)) + (β 0) * q) / d ∧
          b = (x ⬝ᵥ (R *ᵥ (Xminus *ᵥ βminus))) / D ∧
          variance W (μ : Measure (EuclideanSpace ℝ (Fin n))) = σ ^ 2 / d

end

end WantedExt.Biology.PopulationStructureCorrectionWanted
