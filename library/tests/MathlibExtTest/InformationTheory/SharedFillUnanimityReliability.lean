/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SharedFillUnanimityReliability
import Mathlib.Tactic

open Set InformationTheory

-- With a one-third shared-fill chance and one-quarter independent flip rate,
-- unanimity is less reliable despite looking like stronger agreement.
example : let S : ℝ := (1-1/3)*3*(1/4)*(1-1/4); let U := 1-S
    let c : ℝ := (1-1/3)*3*(1/4)*(1-1/4)^2
    let d : ℝ := (1-1/3)*(1-1/4)^3+(1/3)/2
    d/U<c/S := by
  intro S U c d
  exact (shared_fill_unanimity_reliability (1/4) (1/3) (by constructor <;> norm_num)
    (by constructor <;> norm_num)).2.2.2.1.mpr (by norm_num)
