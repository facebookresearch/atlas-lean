/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Generative.BayesClassifier
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Risk in selective classification

A selective classifier pairs a measurable prediction with a measurable decision to reject.
`selectiveErrorProbability` counts wrong predictions that are accepted, without conditioning
on acceptance; `selectiveRejectionProbability` counts rejections regardless of the prediction.
`selectiveClassificationRisk` combines these two probabilities at a given rejection cost.
-/

@[expose] public section

namespace Cslib.MachineLearning.BayesClassifier

open MeasureTheory
open scoped NNReal

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {k : ℕ}

noncomputable def selectiveErrorProbability (μ : Measure (𝓧 × Fin (k + 1)))
    [IsProbabilityMeasure μ] (h : {h : 𝓧 → Fin (k + 1) // Measurable h})
    (r : {r : 𝓧 → Bool // Measurable r}) : ℝ≥0 :=
  μ.toProbabilityMeasure {z | zeroOneLoss z.2 (h.val z.1) = 1 ∧ r.val z.1 = false}

noncomputable def selectiveRejectionProbability (μ : Measure (𝓧 × Fin (k + 1)))
    [IsProbabilityMeasure μ] (r : {r : 𝓧 → Bool // Measurable r}) : ℝ≥0 :=
  μ.toProbabilityMeasure {z | r.val z.1 = true}

/-- **Error, rejection and risk in selective classification.** Let $(X,Y)$ have a probability
law $\mu$ on a measurable space $\mathcal X$ times a discrete set of $K\ge 1$ labels. A selective
classifier has a measurable label map $h$ and a measurable Boolean rejection map $r$, with the
Boolean set discrete. It reports $h(X)$ when $r(X)$ is false and abstains when it is true. Its error
$E=\mu\{(x,y):h(x)\ne y,\ r(x)=\mathrm{false}\}$ uses the original law, not the law conditional on
acceptance. Its rejection probability is $R=\mu\{(x,y):r(x)=\mathrm{true}\}$. For a nonnegative
cost $c<1$, the penalized risk is $(1-c)E+cR$.

Source: [H. Narasimhan, A. K. Menon, W. Jitkrittum and S. Kumar,
*Plugin estimators for selective classification with out-of-distribution detection*
(§2, pp. 2–3, (1); §3.1, p. 4, (4) with $c_{\mathrm{out}}=0$)][narasimhan2024plugin]
(not read; unverified). -/
noncomputable def selectiveClassificationRisk (μ : Measure (𝓧 × Fin (k + 1)))
    [IsProbabilityMeasure μ] (h : {h : 𝓧 → Fin (k + 1) // Measurable h})
    (r : {r : 𝓧 → Bool // Measurable r}) (c : {c : ℝ≥0 // c < 1}) : ℝ≥0 :=
  (1 - c.val) * selectiveErrorProbability μ h r + c.val * selectiveRejectionProbability μ r

end Cslib.MachineLearning.BayesClassifier
