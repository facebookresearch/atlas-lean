/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LocallyFiniteSeries.IntegerSeries

/-! # Tests for integer-indexed finite series -/

open LocallyFiniteSeries

-- The first extension already has a proper nontrivial level at the original index.
example : ∃ X : Stage, ⊥ < X.level 0 ∧ X.level 0 < ⊤ := by
  obtain ⟨X, hX⟩ := Stage.exists_start
  obtain ⟨x, hx, hx'⟩ := IsConcreteLE.exists_of_lt hX.bot_lt
  obtain ⟨l, _, hl⟩ := X.series.1
  obtain ⟨Y, f, hY, hf, _⟩ := X.extend
  refine ⟨Y, bot_lt_iff_ne_bot.mpr ?_, hY.lt_top⟩
  intro he
  have hy := (hf 0 x).mpr hx
  rw [he, Subgroup.mem_bot] at hy
  apply hx'
  rw [← hl, ← hf, hy]
  exact (Y.level l).one_mem

-- Repeated levels allow a trivial group and a kernel series of length zero.
example (E : Type) [Group E] [Subsingleton E] : BoundedSeries (fun _ ↦ (⊥ : Subgroup E)) := by
  exact ⟨⟨0, le_rfl, rfl⟩, ⟨0, le_rfl, Subsingleton.elim _ _⟩, fun _ ↦ Or.inl rfl⟩
