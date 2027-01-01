/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LocallyFiniteVarietyLattice.EvaluationGroup

/-! A matching corner can give a nonzero coordinate. -/

open MathlibExt.GroupTheory.LocallyFiniteVarietyLattice


example {n : ℕ} (i : Fin n) :
    ∃ m : Control n → K, readAt i (Extension.cross m (Profile.cell (tag i), 1)) = 1 := by
  obtain ⟨ρ, _, h⟩ := calibration n
  exact ⟨(ρ seedWord).left.m, by rw [read_cross, ite_eq_left rfl, h]⟩
