/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.EarthScience.LinearClimateFeedback
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-!
# A coordinate check for the linear climate budget

Only the first state coordinate affects shortwave flux. An explicit shortwave temperature
term must not enter the fixed-state longwave contribution.
-/

open EarthScience

private noncomputable def model : LinearClimateFeedback where
  T := 1
  positive := one_pos
  state := fun t _ => 3 * t
  shortwave := fun t x => t + x 0
  outgoing := fun t _ => 2 * t
  stateDiff := by intro i; fun_prop
  netDiff := by fun_prop
  outgoingDiff := by fun_prop

private theorem planck_value : model.planck = -2 := by
  change -deriv (fun t : ℝ => 2 * t) 1 = -2
  have h : HasDerivAt (fun t : ℝ => 2 * t) 2 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).const_mul 2
  rw [h.deriv]

private theorem state_sum : model.nonPlanck = 3 := by
  have h : HasDerivAt (fun u : ℝ => 1 + u - 2) 1 3 :=
    ((hasDerivAt_id (3 : ℝ)).const_add 1).sub_const _
  have hs : HasDerivAt (fun t : ℝ => 3 * t) 3 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).const_mul 3
  norm_num [LinearClimateFeedback.nonPlanck, LinearClimateFeedback.contribution, model,
    Function.update_apply, h.deriv, hs.deriv]

example : model.budget 5 2 = 7 := by
  norm_num [LinearClimateFeedback.budget, LinearClimateFeedback.total, planck_value, state_sum]

example : model.gain (by rw [planck_value]; norm_num) = 3 / 2 := by
  norm_num [LinearClimateFeedback.gain, planck_value, state_sum]
