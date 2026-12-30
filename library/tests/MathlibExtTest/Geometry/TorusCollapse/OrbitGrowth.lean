/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.OrbitGrowth

/-! # Counting shifts at six times the radius for short residue representatives -/

namespace MathlibExt.Geometry.TorusCollapse.Axis

local notation "E(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "D(" n ")" => Fin n → ℤ

variable {n : ℕ} {l ε : ℝ} (A : Axis n l ε)

example {r t : ℝ} (hr : 0 ≤ r)
    (hu : ∀ v : Fin n → ZMod 3, ∃ k, reduce k = v ∧ A.displacement t k ≤ r) :
    3 ^ n ≤ (A.ball t (2 * (↑(3 : ℕ) : ℝ) * r)).card := by
  have hp : 0 < (A.ball t r).card := Finset.card_pos.mpr ⟨_, A.zero_mem t hr⟩
  exact (Nat.le_mul_of_pos_left _ hp).trans (A.growth hr hu (a := 1) (by decide))

end MathlibExt.Geometry.TorusCollapse.Axis
