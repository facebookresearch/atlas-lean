/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.CommonNeighbors

/-! # Full and empty relations -/

namespace MathlibExt.Geometry.MotionIncidences

example (S : Finset ℕ) : (pairs S (fun _ _ => True)).card = S.card ^ 2 := by
  simp [pairs, sq]

example (S : Finset ℕ) : (pairs S (fun _ _ => False)).card = 0 := by
  simp [pairs]

example (S : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] {k : ℕ} (hk : S.card ≤ k ^ 2)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (neighbors S R x ∩ neighbors S R y).card ≤ 1) :
    (pairs S R).card ≤ 3 * S.card * k :=
  card_pairs_le_of_common (d := 1) hk fun x hx y hy e =>
    (h x hx y hy e).trans (Nat.le_add_right _ _)

end MathlibExt.Geometry.MotionIncidences
