/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MixedIntegerLinearProgramming.IndicatorInequality
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Tests for `MathlibExt.Geometry.MixedIntegerLinearProgram.indicator_iff_bigM_row`. -/

open MathlibExt.Geometry.MixedIntegerLinearProgram

-- Concrete 2D box [0, 3] × [0, 2], linear row 2 x₀ + x₁ ≤ 3, tight big-M bound M = 5.
private def box : Set (Fin 2 → ℝ) := {y | 0 ≤ y 0 ∧ y 0 ≤ 3 ∧ 0 ≤ y 1 ∧ y 1 ≤ 2}
private def aVec : Fin 2 → ℝ := ![2, 1]

private theorem dot_aVec (y : Fin 2 → ℝ) : aVec ⬝ᵥ y = 2 * y 0 + y 1 := by
  simp [aVec, dotProduct, Fin.sum_univ_two]

private theorem hM_box : ∀ y ∈ box, aVec ⬝ᵥ y - 3 ≤ 5 := by
  rintro y ⟨_, h0, _, h1⟩
  rw [dot_aVec]
  linarith

-- Case z = 1, active and satisfied (on the boundary 2 x₀ + x₁ = 3).
example : aVec ⬝ᵥ (![1, 1] : Fin 2 → ℝ) ≤ 3 + 5 * (1 - 1) := by
  have hx : (![1, 1] : Fin 2 → ℝ) ∈ box := by simp [box]
  refine (indicator_iff_bigM_row hM_box hx (by simp)).mp ?_
  intro _
  rw [dot_aVec]
  norm_num

-- Case z = 1, violated (2 x₀ + x₁ = 5 > 3): both sides are false.
example : ¬(aVec ⬝ᵥ (![2, 1] : Fin 2 → ℝ) ≤ 3 + 5 * (1 - 1)) := by
  have hx : (![2, 1] : Fin 2 → ℝ) ∈ box := by norm_num [box]
  rw [← indicator_iff_bigM_row hM_box hx (by simp)]
  push Not
  refine ⟨rfl, ?_⟩
  rw [dot_aVec]
  norm_num

-- Case z = 0, tight corner x = (3, 2) where a ⬝ᵥ x - b = 5 = M: both sides hold.
example : ((0 : ℝ) = 1 → aVec ⬝ᵥ (![3, 2] : Fin 2 → ℝ) ≤ 3) ∧
    aVec ⬝ᵥ (![3, 2] : Fin 2 → ℝ) ≤ 3 + 5 * (1 - 0) := by
  have hx : (![3, 2] : Fin 2 → ℝ) ∈ box := by simp [box]
  have hiff := indicator_iff_bigM_row hM_box hx (z := 0) (by simp)
  have hlhs : ((0 : ℝ) = 1 → aVec ⬝ᵥ (![3, 2] : Fin 2 → ℝ) ≤ 3) := by norm_num
  exact ⟨hlhs, hiff.mp hlhs⟩

-- Edge case: n = 0 (empty index type, dot product is identically 0).
example : ((0 : ℝ) = 1 → (0 : Fin 0 → ℝ) ⬝ᵥ 0 ≤ 0) ↔
    (0 : Fin 0 → ℝ) ⬝ᵥ 0 ≤ 0 + 0 * (1 - 0) :=
  indicator_iff_bigM_row (X := Set.univ) (a := 0) (b := 0) (M := 0)
    (fun _ _ => by simp) (Set.mem_univ 0) (by simp)

-- Edge case: negative M when the constraint holds with strict slack on all of X.
example : ∀ x ∈ ({y : Fin 2 → ℝ | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1}),
    ((0 : ℝ) = 1 → aVec ⬝ᵥ x ≤ 5) ↔ aVec ⬝ᵥ x ≤ 5 + (-2) * (1 - 0) := by
  intro x hx
  refine indicator_iff_bigM_row (fun y hy => ?_) hx (by simp)
  rw [dot_aVec]
  linarith [hy.2.1, hy.2.2.2]

-- Sharpness of hM: if M = 4 < 5, at x = (3, 2) and z = 0 the equivalence fails.
example : ¬(((0 : ℝ) = 1 → aVec ⬝ᵥ (![3, 2] : Fin 2 → ℝ) ≤ 3) ↔
    aVec ⬝ᵥ (![3, 2] : Fin 2 → ℝ) ≤ 3 + 4 * (1 - 0)) := by
  rw [dot_aVec]
  norm_num

-- Sharpness of hz: for fractional z = 1/2, the equivalence fails at x = (3, 2) even with valid M.
example : ¬(((1 / 2 : ℝ) = 1 → aVec ⬝ᵥ (![3, 2] : Fin 2 → ℝ) ≤ 3) ↔
    aVec ⬝ᵥ (![3, 2] : Fin 2 → ℝ) ≤ 3 + 5 * (1 - 1 / 2)) := by
  rw [dot_aVec]
  norm_num
