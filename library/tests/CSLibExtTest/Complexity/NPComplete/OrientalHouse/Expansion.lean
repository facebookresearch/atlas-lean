/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Expansion

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

private def unitWire (invert : Bool) : Signed Unit where
  rot := Equiv.refl _
  gate _ := true
  inv _ := invert
  stay _ := rfl
  small _ := .inl rfl
  connected := by
    rintro p _ flip ⟨⟨⟩, a⟩ h ⟨⟨⟩, b⟩
    cases a <;> cases b
    · exact h
    · exact flip () false h
    · exact flip () true h
    · exact h

-- Two unary constraints agree across a positive connection but not a negative one.
example (b : Bool) : (unitWire b).expand.Feasible ↔ b = false := by
  rw [Signed.feasible_iff]
  constructor
  · rintro ⟨v, wire, rules⟩
    have s : v ((), false) = true := rules ((), false)
    have t : v ((), true) = true := rules ((), true)
    simpa [s, t, unitWire] using wire ()
  rintro rfl
  exact ⟨fun _ => true, fun _ => rfl, by simp [Signed.Rule, unitWire]⟩
