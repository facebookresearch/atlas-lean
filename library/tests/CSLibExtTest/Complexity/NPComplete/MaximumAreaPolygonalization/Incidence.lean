/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Incidence

/-!
# Two positions and unit clauses

A unit clause at one of two alternating positions can be met. Unit
clauses at both positions cannot be met together.
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Incidence
open Equiv.Perm

private def step : Equiv.Perm Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩

private def unary : Equiv.Perm {x : Bool // x = true} := 1

example : ∃ u, (system (live := id) step unary).Uniform u ∧
    (system (live := id) step unary).Valid u := by
  apply (valid_iff _ _).mpr
  exact ⟨id, fun _ => rfl, fun x => ⟨x, .refl _ _, x.2⟩⟩

example : ¬Satisfied (live := fun _ => true) step 1 := by
  rintro ⟨u, h, hall⟩
  have ht (x : Bool) : u x = true := by
    obtain ⟨y, hy, hv⟩ := hall ⟨x, rfl⟩
    obtain rfl := sameCycle_one.mp hy
    exact hv
  have := h true
  simp [ht] at this

example : Connected (live := id) step unary := by
  intro p h _ x y
  cases x <;> cases y
  · rfl
  · exact h true
  · exact h false
  · rfl
