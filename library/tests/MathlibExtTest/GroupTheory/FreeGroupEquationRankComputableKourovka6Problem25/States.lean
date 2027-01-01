/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroupEquationRankComputableKourovka6Problem25.States
import Mathlib.Data.ZMod.Basic

namespace MathlibExt.GroupTheory.WordCompression

private def q : Equations (ℕ × ZMod 2) Unit :=
  [([.inl [((1000, 1), true)]], [.inr ((), true)])]

private def z (_ : Unit) : Word (ℕ × ZMod 2) := [((1000, 1), true)]

private theorem fit : q.Fits 2 := by constructor <;> decide

private theorem strict : q.Strict z 1 := by
  constructor
  · simp [q, Equations.Solves, interpret, z]
  · intro i
    exact le_rfl
  · simp [z, FreeGroup.IsReduced]
  · simp [q, Equations.sides, interpret, z, FreeGroup.IsReduced]

example : ¬ q.SmallTags 2 := by
  intro h
  have he := h ((1000, 1), true) (by simp [q, stretches, Equations.sides, List.filterMap_cons,
    Sum.getLeft?])
  exact (by decide : ¬ 1000 < 32 * 2) he

example : ∃ (t : Equations (ℕ × ZMod 2) Unit) (y : Unit → Word (ℕ × ZMod 2)),
    t.Strict y 1 ∧ t.SmallTags 2 := by
  obtain ⟨t, y, h, _, hs, _⟩ := Equations.reindex
    (wt := Prod.snd) (fun w => ⟨(0, w), rfl⟩) fit strict
  exact ⟨t, y, h, hs⟩

example : ∃ j ≤ State.limit 2 (Fintype.card Unit) (Fintype.card (ZMod 2)),
    q.Solution Prod.snd (weight Prod.snd ∘ z) j :=
  State.short (fun w => ⟨(0, w), rfl⟩)
    (by intro w; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]) fit strict

end MathlibExt.GroupTheory.WordCompression
