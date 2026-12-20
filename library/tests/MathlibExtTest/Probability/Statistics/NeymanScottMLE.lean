/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.NeymanScottMLE

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
open MathlibExt.Probability.Statistics.NeymanScott
open WantedExt.Probability.Statistics.NeymanScottWanted (mleVariance)

-- The identity includes the empty sample, where the variance formulas are totalized to zero.
example (y : Fin 0 → Fin 2 → ℝ) : mleVariance y = 0 := by
  rw [mleVariance_eq_conditionalVariance_div_two]
  simp [conditionalVariance]

-- The differences are 2 and -4. The difference-based estimate is 5, and the MLE is 5/2.
example : mleVariance (fun i t : Fin 2 =>
    if i = 0 then (if t = 0 then 3 else 1) else (if t = 0 then 7 else 11)) = (5 : ℝ) / 2 := by
  rw [mleVariance_eq_conditionalVariance_div_two]
  norm_num [conditionalVariance, Fin.sum_univ_two]

section GaussianPairs

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (y : ℕ → Fin 2 → Ω → ℝ) (hind : iIndepFun (fun p : ℕ × Fin 2 => y p.1 p.2) μ)
  (hlaw : ∀ i t, μ.map (y i t) = gaussianReal (i : ℝ) 6)

-- One pair already exhibits the bias, even in a model with varying incidental means.
example : (∫ ω, mleVariance (fun (i : Fin 1) t => y i t ω) ∂μ) = 3 := by
  have hhalf : ((6 : ℝ≥0) : ℝ) / 2 = 3 := by norm_num
  simpa only [hhalf] using
    (mleVariance_inconsistent μ (fun i => (i : ℝ)) 6 (by norm_num) y hind hlaw).1 1 (by decide)

example : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => mleVariance (fun (i : Fin n) t => y i t ω)) atTop
    (𝓝 (3 : ℝ)) := by
  have hhalf : ((6 : ℝ≥0) : ℝ) / 2 = 3 := by norm_num
  simpa only [hhalf] using
    (mleVariance_inconsistent μ (fun i => (i : ℝ)) 6 (by norm_num) y hind hlaw).2

end GaussianPairs
