/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.ElasticNet
import MathlibExt.Probability.Statistics.LassoRestrictedEigenvalue

/-! # Numerical, boundary and minimizer tests for the Gaussian elastic net -/

open MathlibExt.Probability.Statistics.ElasticNet Set Matrix

namespace MathlibExtTest.Probability.Statistics.ElasticNet

noncomputable section

private def profile : Fin 2 → ℝ := ![1 / 2, 1]
private def model : ℝ × (Fin 2 → ℝ) := (1, ![-2, 1])

-- Residuals 1 and 3 give squared loss 10/4. Squared slopes sum to 5, absolute slopes to 3.
-- At α = 1/2 and λ = 2 the total is 5/2 + 2*(5/4 + 3/2) = 8.
private def design : Matrix (Fin 2) (Fin 2) ℝ := ![profile, ![0, 1]]
private def response : Fin 2 → ℝ := ![2, 5]

example : elasticNetObjective design response 2 (1 / 2) model = 8 := by
  norm_num [elasticNetObjective, elasticNetPenalty, linearScore, dotProduct, model, design, response,
    profile, Fin.sum_univ_two]

-- One sample with two indistinguishable sites: the squared loss is identical at both endpoints
-- and their midpoint. The ridge component alone yields a strict midpoint inequality.
private def flatLoss (α : ℝ) (b : Fin 2 → ℝ) : ℝ :=
  elasticNetObjective (N := 1) (fun _ _ => 1) (fun _ => 2) 2 α (0, b)

example : flatLoss (1 / 2) ![1, 1] < (flatLoss (1 / 2) ![2, 0] + flatLoss (1 / 2) ![0, 2]) / 2 := by
  norm_num [flatLoss, elasticNetObjective, elasticNetPenalty, linearScore, dotProduct,
    Fin.sum_univ_one, Fin.sum_univ_two]

example : flatLoss 1 ![1, 1] = (flatLoss 1 ![2, 0] + flatLoss 1 ![0, 2]) / 2 := by
  norm_num [flatLoss, elasticNetObjective, elasticNetPenalty, linearScore, dotProduct,
    Fin.sum_univ_one, Fin.sum_univ_two]

example : StrictConvexOn ℝ univ (elasticNetObjective (N := 1) (ι := Fin 2) (fun _ _ => 1)
    (fun _ => 2) 2 (1 / 2)) :=
  strictConvexOn_elasticNetObjective (by decide) _ _ (by norm_num) (by norm_num [mem_Ico])

-- The convexity assumptions cannot be replaced by just a positive quadratic coefficient:
-- at α = -1, λ = 1 the midpoint of slopes ±1/2 lies above both endpoint values.
private def nullLoss (lam α b : ℝ) : ℝ :=
  elasticNetObjective (N := 1) (ι := Fin 1) 0 0 lam α (0, ![b])

example : (nullLoss 1 (-1) (-1 / 2) + nullLoss 1 (-1) (1 / 2)) / 2 < nullLoss 1 (-1) 0 := by
  norm_num [nullLoss, elasticNetObjective, elasticNetPenalty, linearScore, dotProduct,
    Fin.sum_univ_one]

-- A negative penalty weight also breaks convexity, even at the ridge endpoint.
example : (nullLoss (-1) 0 (-1) + nullLoss (-1) 0 1) / 2 < nullLoss (-1) 0 0 := by
  norm_num [nullLoss, elasticNetObjective, elasticNetPenalty, linearScore, dotProduct,
    Fin.sum_univ_one]

-- At the lasso endpoint the zero-intercept slice is the usual matrix lasso criterion.
example {ι : Type*} [Fintype ι] {N : ℕ} (X : Matrix (Fin N) ι ℝ) (y : Fin N → ℝ)
    (lam : ℝ) (b : ι → ℝ) : elasticNetObjective X y lam 1 (0, b) =
      MathlibExt.Probability.Statistics.LassoRestrictedEigenvalue.lassoObjective X y lam b := by
  simp [elasticNetObjective, elasticNetPenalty, linearScore,
    MathlibExt.Probability.Statistics.LassoRestrictedEigenvalue.lassoObjective, Matrix.mulVec]

-- With no observations only the slope penalty survives, regardless of the intercept.
example : elasticNetObjective (N := 0) (ι := Fin 1) 0 0 2 1 (37, ![-3]) = 6 := by
  norm_num [elasticNetObjective, elasticNetPenalty, Fin.sum_univ_one]

-- Feature names need not be consecutive indices. Ridge supplies uniqueness even for a zero
-- design, while the lasso penalty already fails to be differentiable on this two-feature space.
example (y : Fin 1 → ℝ) : ∃! θ, IsMinOn
    (elasticNetObjective (0 : Matrix (Fin 1) Bool ℝ) y 2 0) univ θ :=
  existsUnique_isMinOn_elasticNetObjective (by decide) _ _ (by norm_num) (by norm_num [mem_Ico])

example : ¬ DifferentiableAt ℝ (elasticNetPenalty (ι := Bool) 1) 0 :=
  not_differentiableAt_elasticNetPenalty (by norm_num)

end

end MathlibExtTest.Probability.Statistics.ElasticNet
