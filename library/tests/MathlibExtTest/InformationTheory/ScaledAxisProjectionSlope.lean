/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ScaledAxisProjectionSlope
import Mathlib.Tactic

open Real Finset InformationTheory

-- When the vertical scatter is four times the horizontal scatter and horizontal
-- changes cost four, the optimal slope is two regardless of the positive cross-total.
example {I : Type*} [Fintype I] (x y : I → ℝ) (cross : 0 < ∑ i, x i*y i)
    (bal : (∑ i,(y i)^2)=4*(∑ i,(x i)^2)) :
    let C := ∑ i,x i*y i; let H := (∑ i,(y i)^2)-4*(∑ i,(x i)^2)
    (H+sqrt (H^2+4*4*C^2))/(2*C)=2 := by
  intro C H
  let s := (H+sqrt (H^2+4*4*C^2))/(2*C)
  have h := scaled_axis_projection_slope x y 4 (by norm_num) cross
  have root : C*s^2+(4*(∑ i,(x i)^2)-(∑ i,(y i)^2))*s=4*C := h.2.1
  rw [bal,sub_self,zero_mul,add_zero] at root
  have sq : s^2=4 := mul_left_cancel₀ cross.ne' (root.trans (mul_comm 4 C))
  have pos : 0<s := h.1; change s=2; nlinarith only [pos,sq]
