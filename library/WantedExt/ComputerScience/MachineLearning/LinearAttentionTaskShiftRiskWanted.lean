/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import MathlibExt.Probability.Moments.CovarianceMatrix

public section

namespace Cslib.MachineLearning.InContextLearning

open MeasureTheory ProbabilityTheory Matrix

/-- **Test risk of linear attention under task shift.** Let $d,N,M$ be positive integers and
$\Lambda$ a real symmetric positive definite $d\times d$ matrix. For a fixed test task, draw
$M$ context pairs and a query pair independently from one probability law $\mu$ on
$\mathbb R^d\times\mathbb R$. Under $\mu$, suppose $X\sim\mathcal N(0,\Lambda)$ and both
$Y^2$ and $Y^2 X^\top X$ are integrable. Write $m$ and $\Sigma$ for the mean vector and
covariance matrix of $YX$. Put $\Gamma_N=(1+1/N)\Lambda+(\operatorname{tr}\Lambda/N)I_d$,
$a=\Lambda^{-1}m$ and $b=\Gamma_N^{-1}m$.

The mean squared error of $X_q^\top\Gamma_N^{-1}(M^{-1}\sum_i Y_i X_i)$ against $Y_q$ equals
the minimum of $\mathbb E[(v^\top X-Y)^2]$ over $v\in\mathbb R^d$, plus
$M^{-1}\operatorname{tr}(\Sigma\Gamma_N^{-2}\Lambda)+(b-a)^\top\Lambda(b-a)$.
`IsLeast` requires the minimum to be attained. As in `CSLibExt.MachineLearning.InContextLearning`
and `CSLibExt.MachineLearning.LinearSelfAttentionGradientDescent`, the last sample is the query;
here the product law samples whole pairs, without imposing a linear label model.

Source: ATLAS roadmap, *Exact test risk of the preconditioned predictor under task shift*,
for this formulation. The page cites R. Zhang, S. Frei, and P. L. Bartlett, *Trained transformers
learn linear models in-context*, Journal of Machine Learning Research 25(49) (2024), 1–55,
Theorem 5, Eq. (16), p. 11, and Appendix B, pp. 39–41, especially Eqs. (47)–(48) and terms II
and III (not read; unverified). -/
theorem_wanted linear_attention_task_shift_risk (d N M : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (Λ : Matrix (Fin d) (Fin d) ℝ) (hΛ : Λ.PosDef)
    (μ : Measure ((Fin d → ℝ) × ℝ)) [hμ : IsProbabilityMeasure μ]
    (hX : μ.map (fun z => WithLp.toLp 2 z.1) = multivariateGaussian 0 Λ)
    (hY : Integrable (fun z => z.2 ^ 2) μ)
    (hYX : Integrable (fun z => z.2 ^ 2 * (z.1 ⬝ᵥ z.1)) μ) :
    let Γ := (1 + 1 / (N : ℝ)) • Λ + (Λ.trace / (N : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)
    let yx (z : (Fin d → ℝ) × ℝ) := z.2 • z.1
    let m := CDIS.meanVector (fun j z => yx z j) μ
    let S := CDIS.covMatrix (fun j z => yx z j) μ
    let a := Λ⁻¹ *ᵥ m
    let b := Γ⁻¹ *ᵥ m
    let risk (v : Fin d → ℝ) := ∫ z, (v ⬝ᵥ z.1 - z.2) ^ 2 ∂μ
    let predict (s : Fin (M + 1) → (Fin d → ℝ) × ℝ) :=
      let avg := (M : ℝ)⁻¹ • ∑ i : Fin M, yx (s i.castSucc)
      (s (Fin.last M)).1 ⬝ᵥ (Γ⁻¹ *ᵥ avg)
    ∃ r : ℝ, IsLeast (Set.range risk) r ∧
      (∫ s, (predict s - (s (Fin.last M)).2) ^ 2 ∂(Measure.pi fun _ : Fin (M + 1) => μ)) =
        r + (M : ℝ)⁻¹ * (S * (Γ⁻¹) ^ 2 * Λ).trace + (b - a) ⬝ᵥ (Λ *ᵥ (b - a))

end Cslib.MachineLearning.InContextLearning
