/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import MathlibExt.InformationTheory.MeasurePinsker
import MathlibExt.Probability.Distributions.SaturatedGammaMixture

/-!
# Checks for the equal-prior test and the one-locus specialisation

Test the ingredients directly: the test libraries do not import wanted declarations.
-/

open MeasureTheory
open MathlibExt.InformationTheory.MeasurePinsker (testError)
open ProbabilityTheory.SaturatedGammaMixture (lowerGamma)

-- The posterior comparison defines a measurable decision region on the sample space.
example (J : ℕ) (p q : Measure (Fin J → ℝ)) :
    MeasurableSet {x | p.rnDeriv (p + q) x ≤ q.rnDeriv (p + q) x} :=
  measurableSet_le (Measure.measurable_rnDeriv _ _) (Measure.measurable_rnDeriv _ _)

-- Identical observation laws give a tie everywhere and chance accuracy.
example (P : Measure ℝ) [IsProbabilityMeasure P] :
    1 - testError P P {x | P.rnDeriv (P + P) x ≤ P.rnDeriv (P + P) x} = 1 / 2 := by
  norm_num [testError]

-- At shape one the two gamma terms give exactly the one-locus expression.
example (c : ℝ) (hc : 0 < c) :
    (1 - lowerGamma 1 (c * Real.log (1 / c) / (1 - c)) / Real.Gamma 1 +
      lowerGamma 1 (Real.log (1 / c) / (1 - c)) / Real.Gamma 1) / 2 =
    c ^ (c / (1 - c)) / 2 + (1 - c ^ (1 / (1 - c))) / 2 := by
  have h (x : ℝ) : lowerGamma 1 x = 1 - Real.exp (-x) := by
    simp only [lowerGamma, sub_self, Real.rpow_zero, mul_one]
    rw [intervalIntegral.integral_comp_neg Real.exp, integral_exp, neg_zero, Real.exp_zero]
  rw [h, h, Real.Gamma_one, one_div c, Real.log_inv, Real.rpow_def_of_pos hc,
    Real.rpow_def_of_pos hc]
  ring_nf

-- Halving the population gives one-locus accuracy 5/8, not its complementary error 3/8.
example :
    let c : ℝ := 1 / 2
    c ^ (c / (1 - c)) / 2 + (1 - c ^ (1 / (1 - c))) / 2 = 5 / 8 := by
  dsimp
  norm_num [show (1 : ℝ) / (1 - 1 / 2) = (2 : ℕ) by norm_num, Real.rpow_natCast]
