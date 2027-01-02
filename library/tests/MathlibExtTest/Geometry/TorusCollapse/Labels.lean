/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.Labels

/-! # An upper bound for the distance between opposite translates -/

namespace MathlibExt.Geometry.TorusCollapse.Axis

local notation "E(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "D(" n ")" => Fin n → ℤ

variable {n : ℕ} {l ε : ℝ} (A : Axis n l ε)

example (t : ℝ) (k : D(n)) :
    A.G.distance (A.σ t + shift k) (A.σ t - shift k) ≤
      A.displacement t k + A.displacement t k := by
  rw [sub_eq_add_neg, ← map_neg, A.between, sub_eq_add_neg]
  simpa only [A.neg] using A.add_le t (-k) (-k)

end MathlibExt.Geometry.TorusCollapse.Axis
