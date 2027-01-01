/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TernaryShear.FormLines

/-! # Moving to coordinates of the base frame -/

open MathlibExt.NumberTheory.TernaryShear Set Filter Topology

example {Z : Set Mat} {y : Mat} {Δ ε : ℝ} (hm : MinimalSet Z) (hy : y ∈ Z)
    (hz : Z ⊆ frames Δ ε) (hd : 0 < Δ) (he : 0 < ε) :
    ∀ᶠ x in 𝓝 y, x ∈ frames Δ ε → ∃ a, form (x * y⁻¹) = J + E a := by
  filter_upwards [hm.near_line hy hz hd he] with x hx h
  exact (onLine_iff (unit_of_det hd (hz hy).1)).mp (hx h)
