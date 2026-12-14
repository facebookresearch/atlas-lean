/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DyadicFrameCountMixtureBand
import Mathlib.Tactic

open InformationTheory

-- Two equally likely survival rates give a strictly larger third normalized drop.
example :
    let rate : Bool → ℝ := fun b => if b then 2/3 else 1/3
    let S := fun n : ℕ => (∑ b : Bool, (1/2 : ℝ)/(1-(rate b)^n))
    let x := (S 2-S 4)/(S 1-S 2)
    x^3/(1-2*x^2)<(S 4-S 8)/(S 1-S 2) := by
  let rate : Bool → ℝ := fun b => if b then 2/3 else 1/3
  have h := dyadic_frame_count_mixture_band (fun _ : Bool => (1/2:ℝ)) rate
    (fun _ => by norm_num) (fun b => by cases b <;> constructor <;> norm_num [rate])
    (by norm_num [Fintype.sum_bool]) 0 1 (by norm_num)
  simp only [one_mul,zero_add] at h
  exact lt_of_le_of_ne h.2.2.2.1 (fun e => by
    have bad := h.2.2.2.2.1.mp e.symm false true; norm_num [rate] at bad)
