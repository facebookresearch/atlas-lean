/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.EarthScience.PlanckRadiativeFeedbackParameter
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-!
# Regression checks for the Planck radiative feedback parameter

A linearised outgoing longwave radiation `OLR T x = A + B T` has feedback parameter `-B`.
-/

open WantedExt.EarthScience

-- With `OLR T x = 200 + 2 T` and no shortwave dependence, the parameter is `-2`
-- (in W m⁻² K⁻¹; the sign convention makes a stabilising Planck response negative).
example :
    (planck_radiative_feedback_parameter 0 (fun _ _ => 240) (fun T _ => 200 + 2 * T) 288
      (fun i => i.elim0) (by norm_num)
      (by fun_prop) (by fun_prop)).1 = -2 := by
  change -deriv (fun T : ℝ => 200 + 2 * T) 288 = -2
  have h : HasDerivAt (fun T : ℝ => 200 + 2 * T) 2 288 := by
    simpa using ((hasDerivAt_id (288 : ℝ)).const_mul 2).const_add 200
  rw [h.deriv]
