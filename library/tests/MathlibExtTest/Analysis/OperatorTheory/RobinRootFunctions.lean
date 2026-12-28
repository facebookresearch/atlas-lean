/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.OperatorTheory.RobinRootFunctions

/-! # Tests for the ranges of the Robin root functions -/

open MathlibExt.Analysis.OperatorTheory Set

-- At target value 1 the even equation has a unique positive root.
example : ∃! z : ℝ, 0 < z ∧ z * Real.tanh z = 1 := by
  obtain ⟨hm, _, hr, _⟩ := robin_root_functions
  have h : (1 : ℝ) ∈ (fun z : ℝ ↦ z * Real.tanh z) '' Ioi 0 := by
    rw [hr]
    exact zero_lt_one
  obtain ⟨z, hz, heq⟩ := h
  exact ⟨z, ⟨hz, heq⟩, fun w hw ↦ hm.injOn hw.1 hz (hw.2.trans heq.symm)⟩

-- The same value is excluded from the odd range.
example : ¬ ∃ z : ℝ, 0 < z ∧ z / Real.tanh z = 1 := by
  obtain ⟨_, _, _, hr, _⟩ := robin_root_functions
  rintro ⟨z, hz, heq⟩
  have h : (1 : ℝ) ∈ (fun z : ℝ ↦ z / Real.tanh z) '' Ioi 0 := ⟨z, hz, heq⟩
  rw [hr] at h
  exact lt_irrefl 1 h
