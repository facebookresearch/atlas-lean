/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LostRankPairCalibration
import Mathlib.Tactic

open InformationTheory Set

-- No insertion between the optimal two-probe thirds can realize the best protected area.
example (b v : ℝ) (ok : 0≤b ∧ b≤v ∧ b+v≤1) (order : 1/3≤v ∧ v≤2/3) :
    let D:=fun a u b v : ℝ=> |a*(1-u)*(-b*v)-(-a*u)*(b*(1-v))|
    min (D (1/3) (1/3) b v) (min (D b v (1/3) (2/3)) (D (1/3) (1/3) (1/3) (2/3)))<1/32 := by
  intro D; have h:=(lost_rank_pair_calibration (1/3) (1/3) b v (1/3) (2/3)
    (by norm_num) ok (by norm_num) order).2.2
  apply lt_of_le_of_ne h.1; intro e; have bad:=(h.2.mp e).1; norm_num at bad
