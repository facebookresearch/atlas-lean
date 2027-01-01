/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.DiniScrew

open DiniScrew Real

-- Neither endpoint of the vertical parameter interval is in the strip.
example (u : ℝ) : (u, 0) ∉ strip ∧ (u, π / 2) ∉ strip := by
  simp [strip]

-- At u = 0 and v = π/4 the image point is independent of the positive pitch.
example (a : ℝ) (ha : 0 < a) :
    let v := π / 2 / 2
    (sin v, 0, cos v + log (tan (v / 2))) ∈ sheet a ha := by
  intro v
  apply ((rules a ha).2.2.2.1 _).mpr
  exact ⟨0, v, half_pos pi_div_two_pos, half_lt_self pi_div_two_pos, by simp⟩
