/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BernoulliRateDistortion

open InformationTheory
open scoped NNReal ENNReal

-- A constant source needs no rate even at zero distortion.
example : finiteRateDistortion (PMF.pure false)
    (fun x y : Bool ↦ if x = y then (0 : ℝ≥0) else 1) 0 = 0 := by
  rw [bernoulli_rate_distortion _ le_rfl (by norm_num [PMF.pure_apply])]
  simp [PMF.pure_apply]

-- At distortion one the rate is zero, not the source entropy minus h(1).
example (p : PMF Bool) (hp : (p true).toReal ≤ 1 / 2) : finiteRateDistortion p
    (fun x y : Bool ↦ if x = y then (0 : ℝ≥0) else 1) 1 = 0 := by
  rw [bernoulli_rate_distortion _ zero_le_one hp, ite_eq_right (by linarith)]
