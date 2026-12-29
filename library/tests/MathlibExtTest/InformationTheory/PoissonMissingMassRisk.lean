/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PoissonMissingMassRisk
import Mathlib.Tactic

open InformationTheory Real

-- Two equiprobable symbols at intensity two. The quadratic risk is exactly exp(-1).
example : let t : ℝ := 2
    let ps : List ℝ := [1/2,1/2]
    let step := fun (p : ℝ) (F : ℝ → ℝ) x => exp (-(t*p))*F (x-p) +
      (t*p)*exp (-(t*p))*F (x+1/t)+(1-exp (-(t*p))-(t*p)*exp (-(t*p)))*F x
    ps.foldr step (fun y => y^2) 0 = exp (-1) := by
  intro t ps step
  have h := (poisson_missing_mass_risk t (by norm_num [t]) ps (by simp [ps])).2.1 0
  change ps.foldr step (fun y => y^2) 0 = _ at h
  rw [h]; norm_num [t,ps]; ring
