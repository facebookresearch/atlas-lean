/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Lie.Basic

/-!
# Two-Engel Lie rings without 3-torsion are two-step nilpotent

If a Lie ring satisfies the `2`-Engel identity `⁅⁅x, y⁆, x⁆ = 0` and has no `3`-torsion, then
all double brackets vanish: `⁅x, ⁅y, z⁆⁆ = 0`. Linearising the Engel identity shows that
`⁅⁅x, y⁆, z⁆` is alternating in `x`, `z`, and the Jacobi identity then gives `3 ⁅x, ⁅y, z⁆⁆ = 0`.

## Main results

* `LieRing.lie_lie_eq_zero_of_two_engel`
-/

@[expose] public section

namespace LieRing

/-- In a Lie ring with `⁅⁅x, y⁆, x⁆ = 0` for all `x`, `y` and no `3`-torsion,
`⁅x, ⁅y, z⁆⁆ = 0` for all `x`, `y`, `z`. -/
theorem lie_lie_eq_zero_of_two_engel {L : Type*} [LieRing L]
    (h3 : ∀ a : L, a + a + a = 0 → a = 0)
    (h : ∀ x y : L, ⁅⁅x, y⁆, x⁆ = 0) :
    ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0 := by
  have lin : ∀ a b c : L, ⁅⁅a, b⁆, c⁆ + ⁅⁅c, b⁆, a⁆ = 0 := by
    intro a b c
    have h1 : ⁅⁅a + c, b⁆, a + c⁆ = 0 := h (a + c) b
    simp only [add_lie, lie_add] at h1
    have h2 : ⁅⁅a, b⁆, a⁆ = 0 := h a b
    have h4 : ⁅⁅c, b⁆, c⁆ = 0 := h c b
    have h5 : ⁅⁅a, b⁆, a⁆ + ⁅⁅c, b⁆, a⁆ + (⁅⁅a, b⁆, c⁆ + ⁅⁅c, b⁆, c⁆) = 0 := h1
    rw [h2, zero_add, h4, add_zero] at h5
    rwa [add_comm] at h5
  have lin' : ∀ a b c : L, ⁅⁅a, b⁆, c⁆ = -⁅⁅c, b⁆, a⁆ := by
    intro a b c
    have h := lin a b c
    exact (add_eq_zero_iff_eq_neg).mp h
  intro x y z
  apply h3
  have eq1 : ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ := leibniz_lie x y z
  have eq2 : ⁅⁅x, y⁆, z⁆ = ⁅⁅y, z⁆, x⁆ := by
    have h1 := lin' x y z
    rw [h1, show ⁅z, y⁆ = -⁅y, z⁆ from by rw [← lie_skew], neg_lie, neg_neg]
  have eq3 : ⁅y, ⁅x, z⁆⁆ = ⁅⁅y, z⁆, x⁆ := by
    have skew : ⁅y, ⁅x, z⁆⁆ = -⁅⁅x, z⁆, y⁆ := by rw [← lie_skew]
    have h1 := lin' x z y
    rw [skew, h1, neg_neg]
  have eq4 : ⁅x, ⁅y, z⁆⁆ = ⁅⁅y, z⁆, x⁆ + ⁅⁅y, z⁆, x⁆ := by rw [eq1, eq2, eq3]
  have eq5 : ⁅⁅y, z⁆, x⁆ = -⁅x, ⁅y, z⁆⁆ := by rw [← lie_skew]
  rw [eq5] at eq4
  nth_rw 1 [eq4]
  abel

end LieRing
