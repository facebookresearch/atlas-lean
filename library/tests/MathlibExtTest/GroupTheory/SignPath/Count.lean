/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SignPath.Count

open MathlibExt.GroupTheory.SignPath

example (α : MulAut G) : ∃ g : G, ∀ x, α x = g * x * g⁻¹ := by
  obtain ⟨g, rfl⟩ := all_inner α
  exact ⟨g, fun x ↦ MulAut.conj_apply g x⟩

example : Nat.card (MulAut G) = 51018336 := card_aut

example : Nat.card G = 3 * Nat.card (MulAut G) := by
  rw [card_group, card_aut]
  rfl
