/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CovarianceOracleRegretFusion
import Mathlib.Tactic

open InformationTheory Real Set

-- Difference variances one and four give equal endpoint regrets of one sixteenth
-- at weight one quarter, even though their separately optimal weights differ.
example : let s := fun c : ℝ => 5-2*c
    let V := fun w c : ℝ => 2*(1-w)^2+3*w^2+2*c*w*(1-w)
    let E := fun w c : ℝ => V w c-V ((1-1/s c)/2) c
    E (1/4) (1/2)=1/16 ∧ E (1/4) 2=1/16 := by
  intro s V E
  have z := covariance_oracle_regret_fusion 2 3 (1/2) 2 (by norm_num) (by norm_num) (by norm_num)
  constructor
  · convert z.2.1 using 1 <;> norm_num [E,V,s]
  · convert z.2.2.1 using 1 <;> norm_num [E,V,s]
