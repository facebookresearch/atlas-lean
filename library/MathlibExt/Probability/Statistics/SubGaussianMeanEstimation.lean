/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.Statistics.CovarianceMatrix

/-!
# Sub-Gaussian mean estimation

The guarantee concerns the error of an estimator, not the tails of the observations.
Only the estimator at the specified failure probability is tested.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Finance.PortfolioVariance (covMatrix)

/-- **Sub-Gaussian mean estimation criterion.** For a class $\mathcal P$ of Borel probability
laws on $\mathbb R^d$, the estimator $T_\delta : (\mathbb R^d)^n \to \mathbb R^d$ is sub-Gaussian
with constant $C$ at confidence $1-\delta$ exactly when the following conditions hold.
The dimension $d$ and sample size $n$ are positive, $0 < \delta < 1$, $C > 0$, and $T_\delta$
is measurable in the sample. It may depend on $\delta$. Each $P \in \mathcal P$ has finite
second moment $\int \|x\|_2^2\,dP(x) < \infty$. For every such $P$ and every independent sample
$X_1,\ldots,X_n$ with common law $P$,

$$
\Pr\left(\|T_\delta(X_1,\ldots,X_n)-\mu\|_2 >
 C\left(\sqrt{\frac{\operatorname{Tr}(\Sigma)}{n}} +
 \sqrt{\frac{\|\Sigma\|_{\mathrm{op}}\log(1/\delta)}{n}}\right)\right) \le \delta.
$$

Here $\mu$ is the mean of $P$, $\Sigma$ is the matrix of covariances of its coordinates,
and the operator norm is induced by the Euclidean norm. We use one constant $C$ for both
terms, uniformly over the class. For an empty class only the parameter and measurability
requirements remain.

Source: [G. Lugosi and S. Mendelson, *Mean estimation and regression under heavy-tailed
distributions—a survey* (arXiv:1906.04280v1, §2, pp. 3–5 and §3.1, pp. 19–20, (3.1) and the
definition following it)][lugosi2019mean]. -/
def IsSubGaussianMeanEstimator {d n : ℕ}
    (laws : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))) (δ C : ℝ)
    (estimate : ℝ → (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < d ∧ 0 < n ∧ δ ∈ Set.Ioo 0 1 ∧ 0 < C ∧ Measurable (estimate δ) ∧
  (∀ P ∈ laws, MemLp id 2 P.toMeasure) ∧
  ∀ P ∈ laws, ∀ {Ω : Type} [MeasurableSpace Ω] (Q : ProbabilityMeasure Ω)
      (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)),
    iIndepFun X Q → (∀ i, IdentDistrib (X i) id Q P) →
      let μ := ∫ x, x ∂P.toMeasure
      let S := covMatrix P.toMeasure (fun (i : Fin d) x => x i)
      Q.toMeasure.real {ω | ‖estimate δ (fun i => X i ω) - μ‖ >
        C * (Real.sqrt (S.trace / n) +
          Real.sqrt (‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖ * Real.log (1 / δ) / n))} ≤ δ

end MathlibExt.Probability.Statistics
