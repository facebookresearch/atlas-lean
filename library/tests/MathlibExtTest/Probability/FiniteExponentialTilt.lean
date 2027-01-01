/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FiniteExponentialTilt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Coordinate responses with two mutually exclusive bits -/

namespace MathlibExtTest.Probability.FiniteExponentialTilt

open WantedExt.Probability.FiniteExponentialTiltWanted Finset

private abbrev Config := Fin 2 → Fin 2
private abbrev leftBit : Config := ![1, 0]
private abbrev rightBit : Config := ![0, 1]

-- The two constant configurations have zero mass. The field favors the first bit
-- by a factor of three, so the tilted probabilities are 3 / 4 and 1 / 4.
private noncomputable def base (x : Config) : ℝ :=
  (if x = leftBit then 1 / 2 else 0) + (if x = rightBit then 1 / 2 else 0)

private noncomputable def field : Fin 2 → ℝ := ![Real.log 3, 0]

private lemma base_nonneg (x : Config) : 0 ≤ base x := by unfold base; positivity

private lemma base_sum (f : Config → ℝ) :
    ∑ x, base x * f x = 1 / 2 * f leftBit + 1 / 2 * f rightBit := by
  classical
  simp [base, add_mul, ite_mul, sum_add_distrib]

private lemma base_total : ∑ x, base x = 1 := by
  have e := base_sum (fun _ ↦ 1)
  norm_num at e
  exact e

private lemma partition : partitionSum base field = 2 := by
  rw [partitionSum, base_sum]
  norm_num [field, leftBit, rightBit, Fin.sum_univ_two, Real.exp_log]

private lemma expectation (f : Config → ℝ) :
    ∑ x, tiltedMass base field x * f x = 3 / 4 * f leftBit + 1 / 4 * f rightBit := by
  unfold tiltedMass
  simp_rw [partition, div_eq_mul_inv, mul_assoc]
  rw [base_sum]
  norm_num [field, leftBit, rightBit, Fin.sum_univ_two, Real.exp_log]
  ring

private lemma mean_left : tiltedMean base field 0 = 3 / 4 := by
  rw [tiltedMean, expectation]; norm_num [leftBit, rightBit]

private lemma mean_right : tiltedMean base field 1 = 1 / 4 := by
  rw [tiltedMean, expectation]; norm_num [leftBit, rightBit]

-- Cross response is negative; differentiating in the bit's own field gives its variance.
example : HasDerivAt (fun t ↦ tiltedMean base (Function.update field 1 t) 0)
    (-(3 / 16 : ℝ)) (field 1) := by
  have d := finiteExponentialTilt_hasDerivAt_mean base base_nonneg base_total field 0 1
  convert d using 1
  rw [tiltedCovariance, mean_left, mean_right]
  simp_rw [mul_assoc, expectation]
  norm_num [leftBit, rightBit]

example : HasDerivAt (fun t ↦ tiltedMean base (Function.update field 0 t) 0)
    (3 / 16 : ℝ) (field 0) := by
  have d := finiteExponentialTilt_hasDerivAt_mean base base_nonneg base_total field 0 0
  convert d using 1
  rw [tiltedCovariance, mean_left]
  simp_rw [mul_assoc, expectation]
  norm_num [leftBit, rightBit]

end MathlibExtTest.Probability.FiniteExponentialTilt
