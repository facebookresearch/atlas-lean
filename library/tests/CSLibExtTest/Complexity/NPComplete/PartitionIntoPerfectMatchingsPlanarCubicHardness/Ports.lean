/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.Ports

/-! # The two channels of the crossing block -/

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic

example {x y : ℕ → Bool} (h : Shape.Balanced .cross x y) :
    x 10 = !(x 3) ∧ x 9 = !(x 11) := Shape.read h (Shape.force h (by decide))

example (south west : Bool) : ∃ z, z 3 = south ∧ z 11 = west ∧
    ∀ y, Shape.Opposite .cross z y → Shape.Balanced .cross z y := by
  let f : ℕ → Bool := fun i =>
    if i = 3 then south else if i = 10 then !south else if i = 9 then !west else west
  have h : Shape.Fits .cross f := by simp [Shape.Fits, f]
  obtain ⟨z, e, b⟩ := Shape.extend h
  exact ⟨z, e 3 (by decide) rfl, e 11 (by decide) rfl, b⟩
