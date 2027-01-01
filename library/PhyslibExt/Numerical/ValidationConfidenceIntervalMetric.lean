/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Numerical.ValidationConfidenceInterval

/-!
# Confidence-interval validation at one operating condition

## i. The metric

`validationMetric` reports the estimated error of a fixed prediction and a closed interval
for the difference between that prediction and the population mean.
-/

public section

namespace PhyslibExt.ValidationConfidenceInterval

open ProbabilityTheory (cdfQuantile studentTMeasure)

/-- The confidence-interval validation metric at one operating condition. For a fixed prediction
`model`, `n ≥ 2` repeated measurements `x` and `0 < α < 1`, it reports `model` minus the sample
mean and a closed interval for `model` minus the population mean. The interval is centred at the
estimate with half-width `t * s / √n`, where `s` is the sample standard deviation with divisor
`n - 1` and `t` is the `1 - α / 2` quantile of Student's t law with `n - 1` degrees of freedom. -/
noncomputable def validationMetric {n : ℕ} (model : ℝ) (x : Fin n → ℝ) (α : ℝ) : ℝ × Set ℝ :=
  (validationErrorEstimate model x,
    validationInterval model x (cdfQuantile (studentTMeasure (n - 1)) (1 - α / 2)))

/-- Unfolds `validationMetric`, whose body is not exposed outside this module, for rewriting:
it is the pair of `validationErrorEstimate` and `validationInterval` at
`cdfQuantile (studentTMeasure (n - 1)) (1 - α / 2)`. -/
lemma validationMetric_def {n : ℕ} (model : ℝ) (x : Fin n → ℝ) (α : ℝ) :
    validationMetric model x α =
      (validationErrorEstimate model x,
        validationInterval model x (cdfQuantile (studentTMeasure (n - 1)) (1 - α / 2))) := by
  rw [validationMetric]

end PhyslibExt.ValidationConfidenceInterval
