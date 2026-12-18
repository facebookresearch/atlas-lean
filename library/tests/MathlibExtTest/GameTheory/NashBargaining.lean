/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NashBargaining
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.NashBargaining Set

-- Disagreement (0,0) is not feasible, but both players strictly benefit throughout this box.
private def box : Problem where
  feasible := Icc (1, 1) (3, 4)
  disagreement := 0
  compact := isCompact_Icc
  convex := by rw [Icc_prod_eq]; exact (convex_Icc _ _).prod (convex_Icc _ _)
  lower := by
    intro x hx
    exact ⟨zero_le_one.trans hx.1.1, zero_le_one.trans hx.1.2⟩
  improvable := ⟨(3, 4), by norm_num [Prod.le_def], by norm_num, by norm_num⟩

example : (nash box).1 = (3, 4) := by
  apply nash_unique.1.pareto
  · norm_num [box, Prod.le_def]
  · exact (nash box).2.2

-- The upper-right endpoint is the only point reaching its product of gains.
example {x : ℝ × ℝ} (hx : x ∈ box.feasible) (hm : IsMaxOn box.product box.feasible x) :
    x = (3, 4) := by
  rw [(isMaxOn_product_iff box hx).mp hm]
  exact nash_unique.1.pareto box _ (by norm_num [box, Prod.le_def]) (nash box).2.2
