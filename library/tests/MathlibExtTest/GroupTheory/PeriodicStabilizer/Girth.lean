/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Girth

/-! In a relative girth extension the first letter cannot lie in the old group. -/

open MathlibExt.GroupTheory.PeriodicStabilizer

example {H B : Type} [Group H] [Group B] (j : H →* B) (u v : B)
    (h : Short j (fun x => x = u ∨ x = u⁻¹ ∨ x = v ∨ x = v⁻¹)) :
    u ∉ j.range := by
  rintro ⟨a, ha⟩
  obtain ⟨x, y, l, k, e, _⟩ := h Unit (fun _ => u) (fun _ => a) (fun _ => 1)
    [()] (by simp) (by decide) (fun _ _ => .inl rfl) (by simp [ha])
  have := congrArg List.length e
  simp only [List.length_cons, List.length_nil, List.length_append] at this
  omega
