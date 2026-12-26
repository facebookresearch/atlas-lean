/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.Separated

/-! # A nonempty family yields at least one selected translate -/

namespace MathlibExt.Geometry.TorusCollapse.Axis

local notation "E(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "D(" n ")" => Fin n → ℤ

variable {n : ℕ} {l ε : ℝ} (A : Axis n l ε)

example {r t : ℝ} (hr : 0 ≤ r) (S : Finset (D(n))) (hs : S.Nonempty) :
    ∃ T ⊆ S, T.Nonempty ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → r ≤ A.G.distance (A.σ t + shift i) (A.σ t + shift j) := by
  obtain ⟨T, ht, hc, hp⟩ := A.select t hr S
  exact ⟨T, ht, Finset.card_pos.mp
    (Nat.pos_of_mul_pos_right ((Finset.card_pos.mpr hs).trans_le hc)), hp⟩

end MathlibExt.Geometry.TorusCollapse.Axis
