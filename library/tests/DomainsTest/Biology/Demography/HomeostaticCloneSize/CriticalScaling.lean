/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Demography.HomeostaticCloneSize.CriticalScaling
import Mathlib.Tactic.NormNum

/-! # Boundary checks for critical clone scaling -/

open Filter SurvivingClone MathlibExt.Probability.LinearBirthDeath
open scoped Topology

-- One founder at time zero, including the zeroth power of a zero geometric ratio.
example : mass 2 0 1 = 1 ∧ mass 2 0 2 = 0 := by
  norm_num [mass, prob_zero_time]

-- With a*t = 2 the strict tail above x = 1 starts at size three, not two.
example : mass 1 2 (⌊(1 : ℝ) * 2 * 1⌋₊ + 1) = 4 / 27 := by
  norm_num [mass, prob, extinctionProb, geomRatio]

-- Each symmetric outcome has probability 1/2 and the division rate is four.
example : HasSum (fun j : ℕ => (j + 1 : ℝ) * mass 2 1 (j + 1)) 3 := by
  simpa only [show (1 / 2 : ℝ) * 4 = 2 by norm_num, mul_one, show (1 : ℝ) + 2 = 3 by norm_num]
    using ((scaleLaw (1 / 2) 4 (by norm_num) (by norm_num)).1 1 (by norm_num)).2.2

-- At threshold zero the entire positive-size series is included.
example : Tendsto (fun t : ℝ => ∑' j : ℕ, mass 2 t (j + 1)) atTop (𝓝 1) := by
  simpa only [show (1 / 2 : ℝ) * 4 = 2 by norm_num, mul_zero, Nat.floor_zero, zero_add,
    neg_zero, Real.exp_zero] using
    (scaleLaw (1 / 2) 4 (by norm_num) (by norm_num)).2 0 le_rfl

-- Real time, nonconstant cutoff, and a non-unit birth and death rate.
example : Tendsto (fun t : ℝ => ∑' j : ℕ, mass 2 t (⌊2 * t⌋₊ + j + 1)) atTop
    (𝓝 (Real.exp (-1))) := by
  simpa only [show (1 / 2 : ℝ) * 4 = 2 by norm_num, mul_one] using
    (scaleLaw (1 / 2) 4 (by norm_num) (by norm_num)).2 1 (by norm_num)
