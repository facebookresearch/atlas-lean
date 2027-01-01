/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Orbit

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

private def strip : OrientalHouseInstance := ((0, 0), (0, 1), [[(1, 4), (2, 0)]])
private def left : Cell strip := (⟨0, by decide⟩, ⟨0, by decide⟩)
private def right : Cell strip := (⟨0, by decide⟩, ⟨1, by decide⟩)

private lemma strip_cases (x : Cell strip) : x = left ∨ x = right := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := x
  change a < 1 at ha
  change b < 2 at hb
  obtain rfl : a = 0 := by omega
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  · exact .inl rfl
  · exact .inr rfl

example : OrientalHouseFeasible strip := by
  let f := Equiv.swap left right
  have ho : OneOrbit f := by
    intro p h x hx y
    rcases strip_cases x with rfl | rfl <;> rcases strip_cases y with rfl | rfl
    · exact hx
    · simpa [f] using h _ hx
    · simpa [f] using h _ hx
    · exact hx
  apply ho.feasible left right rfl rfl (Equiv.swap_apply_right _ _)
  · intro x hx
    rw [(strip_cases x).resolve_right hx, show f left = right from Equiv.swap_apply_left _ _]
    exact ⟨4, .inr (.inr (.inr ⟨rfl, rfl, rfl⟩))⟩
  intro x hx
  rcases strip_cases x with rfl | rfl
  · refine ⟨(· = left), rfl, .inr ?_⟩
    rintro y rfl
    rw [show f left = right from Equiv.swap_apply_left _ _]
    exact ⟨by decide, by rw [ite_eq_right (by decide)]; exact .inr (.inr (.inr ⟨rfl, rfl, rfl⟩))⟩
  · exact (hx rfl).elim
