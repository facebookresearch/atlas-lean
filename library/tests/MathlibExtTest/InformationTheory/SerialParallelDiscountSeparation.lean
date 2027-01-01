/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SerialParallelDiscountSeparation
import Mathlib.Tactic

open InformationTheory

-- Rates one and three: discounts one and three can agree, while two and four disagree
-- in opposite directions with the very same serial means.
example : let Q := fun u v z : ℝ => 1/((1+u*z)*(1+v*z))
    ∃ u>0,∃ v>u,Q u v 1=9/20 ∧ Q u v 3=5/28 ∧ Q u v 2<4/15 ∧ 9/70<Q u v 4 := by
  intro Q
  obtain ⟨u,up,v,uv,x,y,h⟩ := serial_parallel_discount_separation 1 3 1 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have signed := h u v x y
  have a := ((signed 2 (by norm_num)).1).mpr (by constructor <;> norm_num)
  have b := ((signed 4 (by norm_num)).2).mpr (Or.inr (by norm_num))
  change Q u v 1=_ at x; change Q u v 3=_ at y
  change Q u v 2<_ at a; change _<Q u v 4 at b
  norm_num at x y a b; exact ⟨u,up,v,uv,x,y,a,b⟩
