/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Derangements.FixedPoints

open Filter Function
open scoped Topology

set_option linter.privateModule false

/-- The public limit gives `exp (-1) / 2` for exactly two fixed points. -/
private theorem tendsto_exactly_two_fixedPoints :
    Tendsto (fun n : ℕ =>
      (Nat.card {σ : Equiv.Perm (Fin n) // (fixedPoints σ).ncard = 2} : ℝ) / n.factorial)
      atTop (𝓝 (Real.exp (-1) / 2)) := by
  simpa [Nat.factorial] using Equiv.Perm.tendsto_card_fixedPoints_eq_div_factorial 2

/-- The identity witnesses a permutation with exactly two fixed points. -/
private theorem exactly_two_fixedPoints_nonempty :
    Nonempty {σ : Equiv.Perm (Fin 2) // (fixedPoints σ).ncard = 2} := by
  exact ⟨⟨Equiv.refl _, by simp⟩⟩

/-- The count is zero on a one-element type when two fixed points are requested. -/
private theorem exactly_two_fixedPoints_card_fin_one :
    Nat.card {σ : Equiv.Perm (Fin 1) // (fixedPoints σ).ncard = 2} = 0 := by
  refine Nat.card_eq_zero.mpr (.inl ⟨fun σ => ?_⟩)
  have h := (fixedPoints σ.val).ncard_le_card
  simp [σ.property] at h
