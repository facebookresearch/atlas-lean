/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.TumourBurdenRadiation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Set WantedExt.Biology.TumourBurdenRadiationWanted

-- Without radiation the ordinary exponential solves the equation on the closed half-line.
example : MonotoneOn Real.exp (Ici 0) := by
  have h := tumour_burden_exponential_kill 1 0 1 1 one_pos one_pos le_rfl one_pos
    Real.exp Real.exp_zero (fun t _ => by
      simpa [rate] using (Real.hasDerivAt_exp t).hasDerivWithinAt (s := Ici 0))
  exact h.2.2.2.2.2.2.2.1 zero_le_one

-- When kill and growth initially balance, the critical time is the left endpoint.
example (p lam : ℝ) (hp : 0 < p) : tStar p p lam = 0 := by
  simp [tStar, hp.ne']

-- With a larger initial kill, the rate vanishes at a positive time.
example : tStar 1 (Real.exp 1) 1 = 1 ∧ rate 1 (Real.exp 1) 1 1 = 0 := by
  simp [tStar, rate, Real.exp_neg, Real.exp_ne_zero]
