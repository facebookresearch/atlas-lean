/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CorrelatedUpdatePhaseRegret
import Mathlib.Tactic

open InformationTheory Set

-- With marginals 9/16 and 7/16 the unique safe phase is 32/63, not half a cycle.
example : let z:=fun c t : ℝ => (1-7/16*t)/(1-c)
    let A:=fun c t : ℝ => t*(7/16)*z c t+t^2/2+(1-t)*(z c t-1+t)+(1-t)^2/2
    ∀ t∈Icc (0:ℝ) 1,(∀ c∈Icc (0:ℝ) (7/16),A c t-A c (c/(2*(9/16)*(7/16)))≤4/63) ↔ t=32/63 := by
  intro z A t ht; have h:=(correlated_update_phase_regret (9/16) (7/16) (by norm_num) (by norm_num)
    (by norm_num)).2.2.2 t ht
  have root : Real.sqrt (9/16:ℝ)=3/4 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  convert h using 2 <;> norm_num [A,z,root]
