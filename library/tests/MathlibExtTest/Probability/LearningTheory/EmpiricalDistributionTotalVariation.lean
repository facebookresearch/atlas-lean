/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LearningTheory.EmpiricalDistributionTotalVariation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Tests for the total variation bound for the empirical distribution

* For the uniform distribution on two points, twelve samples are within total variation $1/2$ of it
  with probability at least $1/2$.

The example has no hypothesis.
-/

namespace MathlibExtTest.Probability.LearningTheory.EmpiricalDistributionTotalVariation

open Finset MathlibExt.Probability.LearningTheory MathlibExt.Probability.MarkovMixing

-- the uniform distribution on two points
private noncomputable def coin : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])

/-- For the uniform distribution on two points, twelve samples are within total variation $1/2$
of it with probability at least $1/2$. -/
example : 1 - 1 / 2 ≤ ∑ x ∈ univ.filter (fun x : Fin 12 → Fin 2 =>
      tvDist (empFreq x) (fun i => (coin i).toReal) ≤ 1 / 2), ∏ j, (coin (x j)).toReal := by
  refine highProbability_tvDist_empFreq_le (by norm_num) coin (by norm_num) (by norm_num)
    (by norm_num) ?_
  have h4 : Real.log (2 / (1 / 2)) = 2 * Real.log 2 := by
    rw [show (2 : ℝ) / (1 / 2) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [h4]
  have := Real.log_two_lt_d9
  norm_num
  linarith

end MathlibExtTest.Probability.LearningTheory.EmpiricalDistributionTotalVariation
