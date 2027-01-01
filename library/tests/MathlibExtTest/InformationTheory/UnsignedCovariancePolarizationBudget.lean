/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnsignedCovariancePolarizationBudget
import Mathlib.Tactic

open InformationTheory Set

-- With noise scales 2 and 3, correlation in [0,1/2], positive loading and interior allocation,
-- the joint ceiling fixes the loading at 2/3 and the plus budget fraction at 5/8.
example (t p : ℝ) (tp : 0<t) (pi : p∈Ioo (0:ℝ) 1) :
    let z := ((2:ℝ)^2+(3*t)^2)/(2*t*2*3)
    (∀ r∈Icc (0:ℝ) (1/2),(z+r)^2/p+(z-r)^2/(1-p)≤64/15) ↔ t=2/3 ∧ p=5/8 := by
  intro z
  have h := (unsigned_covariance_polarization_budget 2 3 (1/2) (by norm_num) (by norm_num)
    (by constructor <;> norm_num)).2.2 t tp p pi
  convert h using 1 <;> norm_num [z]
