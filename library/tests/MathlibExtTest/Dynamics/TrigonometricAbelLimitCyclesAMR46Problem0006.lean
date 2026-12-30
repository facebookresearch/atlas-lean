/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.TrigonometricAbelLimitCyclesAMR46Problem0006
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Tests for the upper bound and its attainment by three distinct initial values. -/

namespace MathlibExtTest.Dynamics.TrigonometricAbelLimitCyclesAMR46Problem0006

open MathlibExt.Dynamics.TrigonometricAbelLimitCyclesAMR46Problem0006Wanted

example : ¬ ({0, 1, 2, 3} : Set ℝ) ⊆ limitCycleValues ![1, 2, -1] ![2, -1, 3] := by
  intro hs
  have hc : ({0, 1, 2, 3} : Set ℝ).encard = 4 := by
    apply Set.encard_eq_four.mpr
    exact ⟨0, 1, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, rfl⟩
  have h := (Set.encard_mono hs).trans (maxThreeLimitCycles_holds.1 _ _)
  rw [hc] at h
  norm_num at h

example : ∃ a b : Fin 3 → ℝ, ∃ u v w : ℝ, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
    u ∈ limitCycleValues a b ∧ v ∈ limitCycleValues a b ∧ w ∈ limitCycleValues a b := by
  obtain ⟨a, b, h⟩ := maxThreeLimitCycles_holds.2
  obtain ⟨u, v, w, huv, huw, hvw, he⟩ := Set.encard_eq_three.mp h
  exact ⟨a, b, u, v, w, huv, huw, hvw, by simp [he], by simp [he], by simp [he]⟩

end MathlibExtTest.Dynamics.TrigonometricAbelLimitCyclesAMR46Problem0006
