/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CoarserCompleteness.CompactCore

/-! Tests of character extension from an open subgroup and algebraic point separation. -/

open CoarserCompleteness

example {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (H : AddSubgroup G) (ho : IsOpen (H : Set G)) (χ : H →ₜ+ AddCircle (1 : ℝ)) :
    ∃ g : G →ₜ+ AddCircle (1 : ℝ), ∀ x : H, g x = χ x := by
  exact extend_character H (fun _ _ h => ⟨H, ho, le_rfl, h⟩) χ

example : ∃ χ : ℤ →+ AddCircle (1 : ℝ), χ 1 ≠ 0 := algebraic_character one_ne_zero
