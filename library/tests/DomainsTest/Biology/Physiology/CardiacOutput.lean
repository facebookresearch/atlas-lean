/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.CardiacOutput

open WantedExt.Biology.CardiacOutput

-- Every nonnegative stroke volume can be represented by an admissible pair of volumes.
example (h s : ℝ) (hh : 0 ≤ h) (hs : 0 ≤ s) :
    (cardiacOutput h s 0 hh le_rfl hs).1 = h * s := by
  change h * (s - 0) = h * s
  rw [sub_zero]

example (V_d V_s : ℝ) (hV_s : 0 ≤ V_s) (hV_sV_d : V_s ≤ V_d) :
    (cardiacOutput 0 V_d V_s le_rfl hV_s hV_sV_d).1 = 0 := by
  rw [(cardiacOutput 0 V_d V_s le_rfl hV_s hV_sV_d).2.1, zero_mul]

-- At 75 beats/min, a stroke volume of 130 − 60 = 70 mL gives 5,250 mL/min.
example : (cardiacOutput 75 130 60 (by norm_cast) (by norm_cast) (by norm_cast)).1 = 5250 := by
  change (75 : ℝ) * (130 - 60) = 5250
  rw [show (130 : ℝ) - 60 = 70 by rw [sub_eq_iff_eq_add]; norm_cast]
  norm_cast
