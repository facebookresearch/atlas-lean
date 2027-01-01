/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Covariance

/-!
# Linear attention under covariate shift

The prediction limits as the test context grows and then as the training prompt grows.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace WantedExt.ComputerScience.CovariateShiftLimit

/-- Fix a positive dimension $d$, two real symmetric positive definite $d \times d$ matrices
$\Lambda$ and $\Lambda_{\mathrm{test}}$, and vectors $w,x_q \in \mathbb R^d$. On a probability space
let $X_0,X_1,\ldots$ be independent draws from a common centred law with finite second moments
and covariance $\Lambda_{\mathrm{test}}$. Write $y_i = w^\top X_i$.

For each positive integer $N$, put $\Gamma_N=(1+1/N)\Lambda+(\operatorname{tr}(\Lambda)/N)I$.
As the positive context length $M$ tends to infinity, the prediction
$x_q^\top\Gamma_N^{-1}(M^{-1}\sum_{i=0}^{M-1} y_i X_i)$ converges almost surely to
$x_q^\top\Gamma_N^{-1}\Lambda_{\mathrm{test}}w$. As $N$ tends to infinity this value converges to
$x_q^\top\Lambda^{-1}\Lambda_{\mathrm{test}}w$.

For $c>0$, if the test law is the image of a training probability law of covariance $\Lambda$
under multiplication by $c$, then $\Lambda_{\mathrm{test}}=c^2\Lambda$. Whenever this covariance
identity holds, the final limit is $c^2 x_q^\top w$, different from $x_q^\top w$ if $c\ne 1$
and $x_q^\top w\ne 0$.

Source: R. Zhang, S. Frei, and P. L. Bartlett, Trained transformers learn linear models
in-context, Journal of Machine Learning Research 25(49) (2024), 1–55, Section 4.2, Eq. (17)
and the covariate-shift calculation, pp. 13–14. -/
theorem_wanted preconditioned_covariate_limit
    {d : ℕ} (hd : 1 ≤ d) (Λ Λtest : Matrix (Fin d) (Fin d) ℝ)
    (hΛ : Λ.PosDef) (hΛtest : Λtest.PosDef) (w xq : Fin d → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Fin d → ℝ) (hindep : iIndepFun X μ)
    (hiid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hL2 : ∀ j, MemLp (fun ω => X 0 ω j) 2 μ)
    (hmean : ∀ j, ∫ ω, X 0 ω j ∂μ = 0)
    (hcov : ∀ j k, covariance (fun ω => X 0 ω j) (fun ω => X 0 ω k) μ = Λtest j k) :
    let Γ (N : ℕ) := (1 + 1 / (N : ℝ)) • Λ + (Λ.trace / (N : ℝ)) • 1
    let y (i : ℕ) (ω : Ω) := dotProduct w (X i ω)
    let predict (N M : ℕ) (ω : Ω) := dotProduct xq ((Γ N)⁻¹.mulVec
      ((M : ℝ)⁻¹ • ∑ i ∈ Finset.range M, y i ω • X i ω))
    let fixedLimit (N : ℕ) := dotProduct xq ((Γ N)⁻¹.mulVec (Λtest.mulVec w))
    let finalLimit := dotProduct xq (Λ⁻¹.mulVec (Λtest.mulVec w))
    (∀ N : ℕ, 1 ≤ N → ∀ᵐ ω ∂μ,
      Tendsto (fun M => predict N M ω) atTop (𝓝 (fixedLimit N))) ∧
    Tendsto fixedLimit atTop (𝓝 finalLimit) ∧
    ∀ c : ℝ, 0 < c →
      (∀ ν : Measure (Fin d → ℝ), IsProbabilityMeasure ν →
        (∀ j k, covariance (fun x => x j) (fun x => x k) ν = Λ j k) →
        IdentDistrib (X 0) (fun x => c • x) μ ν → Λtest = c ^ 2 • Λ) ∧
      (Λtest = c ^ 2 • Λ → finalLimit = c ^ 2 * dotProduct xq w ∧
        (c ≠ 1 → dotProduct xq w ≠ 0 → finalLimit ≠ dotProduct xq w))

end WantedExt.ComputerScience.CovariateShiftLimit
