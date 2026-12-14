/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ConflictingPriorBitRouter
import Mathlib.Tactic

open InformationTheory

-- Although neither deterministic placement can help both priors, private randomization can.
example :
    let u := fun x t y : ℝ => (2/7)*(3/5*x+3/10*t+1/10*y)-(5/7)*(1/10*x+3/10*t+3/5*y)
    let v := fun x t y : ℝ => (2/7)*(1-(1/10*x+3/10*t+3/5*y))-(5/7)*(1-(3/5*x+3/10*t+1/10*y))
    let b := Set.Icc (0:ℝ) 1; let s := ({0,1} : Set ℝ)
    (∃ x∈b, ∃ t∈b, ∃ y∈b, 0<u x t y ∧ 0<v x t y) ∧
      ¬∃ x∈s, ∃ t∈s, ∃ y∈s, 0<u x t y ∧ 0<v x t y := by
  have h := @conflicting_prior_bit_router (2/7) (2/7) (3/5) (3/10) (1/10) (1/10) (3/10) (3/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  dsimp only
  constructor
  · convert h.2.1.mpr (by norm_num) using 1; norm_num
  · intro q; apply (show ¬_ from by norm_num) (h.2.2.mp (by convert q using 1; norm_num))
