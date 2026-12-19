/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.MultivariateGaussianSum

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for independent sums of multivariate Gaussian vectors

The example applies the sum theorem to the two coordinates of a product of the Gaussian measures
with means `(1, 2)` and `(3, 7)` and covariance matrices `diag(2, 5)` and `diag(3, 4)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix WithLp

namespace MathlibExtTest.Probability.Distributions.MultivariateGaussianSum

/-- The coordinates of a product of two Gaussian measures are independent, so their sum has the
summed mean `(4, 9)` and the summed covariance matrix `diag(5, 9)`. -/
example : (Measure.pi fun k : Fin 2 =>
      multivariateGaussian (![toLp 2 ![1, 2], toLp 2 ![3, 7]] k)
        (![diagonal ![2, 5], diagonal ![3, 4]] k : Matrix (Fin 2) (Fin 2) ℝ)).map
      (fun ω => ∑ k, ω k) =
    multivariateGaussian (toLp 2 ![4, 9]) (diagonal ![5, 9]) := by
  have hS : ∀ k : Fin 2,
      (![diagonal ![2, 5], diagonal ![3, 4]] k : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    intro k
    fin_cases k
    · exact (PosDef.diagonal fun i => by fin_cases i <;> norm_num).posSemidef
    · exact (PosDef.diagonal fun i => by fin_cases i <;> norm_num).posSemidef
  refine (map_sum_multivariateGaussian_of_iIndepFun
    (X := fun k (ω : Fin 2 → EuclideanSpace ℝ (Fin 2)) => ω k)
    (fun k => (measurable_pi_apply k).aemeasurable)
    (iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id) hS
    (fun k => (measurePreserving_eval _ k).map_eq)).trans ?_
  congr 1
  · ext i
    fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num

end MathlibExtTest.Probability.Distributions.MultivariateGaussianSum
