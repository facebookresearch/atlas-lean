/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.LinearProgramming.ImprovingRays

/-! Test both objective signs at time one, starting at zero in the feasible region. -/

open Matrix MathlibExt.Geometry.LinearProgrammingWanted.ConvexGeometry

/-- With no primal variables, the impossible bound `0 ≤ -1` yields a dual value below zero. -/
example : ∃ y : Fin 1 → ℝ, 0 ≤ y ∧ (-1 : Fin 1 → ℝ) ⬝ᵥ y < 0 := by
  let A : Matrix (Fin 1) (Fin 0) ℝ := 0
  obtain ⟨dual, ray, _⟩ := ImprovingRays.both A (-1) 0
  have hP : (⟨0, -1, A⟩ : LinearProgram 0 1).feasible = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
    have h : (A *ᵥ x) 0 ≤ (-1 : Fin 1 → ℝ) 0 := hx.1 0
    simp [A] at h
    exact not_le.mpr zero_lt_one h
  have hy := (dual 0).mpr ⟨by rw [mulVec_zero], le_rfl⟩
  obtain ⟨v, _, _, hv, step⟩ := ray hP ⟨0, hy⟩
  obtain ⟨hmem, hval⟩ := step 0 hy 1 zero_le_one
  refine ⟨0 + (1 : ℝ) • v, hmem.2, ?_⟩
  rwa [hval, dotProduct_zero, zero_add, one_mul]

/-- With no primal constraints, the dual bound `1 ≤ 0` forces a positive primal value. -/
example : ∃ x : Fin 1 → ℝ, 0 ≤ x ∧ (1 : Fin 1 → ℝ) ⬝ᵥ x > 0 := by
  let A : Matrix (Fin 0) (Fin 1) ℝ := 0
  obtain ⟨dual, _, ray⟩ := ImprovingRays.both A 0 1
  have hD : (⟨-0, -1, -Aᵀ⟩ : LinearProgram 0 1).feasible = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun y hy ↦ ?_
    have h := ((dual y).mp hy).1 0
    simp [A] at h
    exact not_le.mpr zero_lt_one h
  have hx : 0 ∈ (⟨1, 0, A⟩ : LinearProgram 1 0).feasible := ⟨by rw [mulVec_zero], le_rfl⟩
  obtain ⟨u, _, _, hu, step⟩ := ray hD ⟨0, hx⟩
  obtain ⟨hmem, hval⟩ := step 0 hx 1 zero_le_one
  refine ⟨0 + (1 : ℝ) • u, hmem.2, ?_⟩
  rwa [hval, dotProduct_zero, zero_add, one_mul]
