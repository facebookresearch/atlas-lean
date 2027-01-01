/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.CircleSquaring.Translations

/-! # Coverage of the closed square -/

open MathlibExt.Geometry.CircleSquaring Real

example : ∃ (f : Plane → Plane) (x : Plane),
    ‖x‖ ≤ 1 ∧ (∀ i, f x i = √π) ∧
    ((fun y => f y - y) '' Metric.closedBall (0 : Plane) 1).Finite := by
  obtain ⟨f, hf, hfin⟩ := disc_square_translations
  let corner : Plane := WithLp.toLp 2 fun _ => √π
  have hc : corner ∈ {x : Plane | ∀ i, 0 ≤ x i ∧ x i ≤ √π} :=
    fun _ => ⟨Real.sqrt_nonneg _, le_rfl⟩
  obtain ⟨x, hx, h⟩ := hf.surjOn hc
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact ⟨f, x, hx, fun i => by rw [h], hfin⟩
