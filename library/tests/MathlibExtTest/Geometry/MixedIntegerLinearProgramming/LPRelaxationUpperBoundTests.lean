/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MixedIntegerLinearProgramming.LPRelaxationUpperBound
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Tests for `relaxation_objective_le_of_isLUB`. -/

open MathlibExt.Geometry MathlibExt.Geometry.MixedIntegerLinearProgram
open MathlibExt.Geometry.LinearProgrammingWanted.ConvexGeometry

-- 1-variable pure IP: max x subject to x ≤ B, x ≥ 0, x ∈ ℤ.
private def oneVarIP (B : ℝ) : MixedIntegerLinearProgram 1 1 where
  relaxation := { c := ![1], b := ![B], A := !![1] }
  integralCoordinates := {0}

private theorem oneVarIP_obj (B : ℝ) (x : Fin 1 → ℝ) :
    (oneVarIP B).relaxation.objective x = x 0 := by
  simp [oneVarIP, LinearProgram.objective, dotProduct]

private theorem oneVarIP_rel_feas (B : ℝ) (x : Fin 1 → ℝ) :
    x ∈ (oneVarIP B).relaxation.feasible ↔ x 0 ≤ B ∧ 0 ≤ x 0 := by
  constructor
  · rintro ⟨hA, h0⟩
    refine ⟨?_, h0 0⟩
    simpa [oneVarIP, Matrix.mulVec, dotProduct] using hA 0
  · rintro ⟨hB, h0⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i; simpa [oneVarIP, Matrix.mulVec, dotProduct] using hB
    · fin_cases j; exact h0

private theorem oneVarIP_isLUB {B : ℝ} (hB : 0 ≤ B) :
    IsLUB ((oneVarIP B).relaxation.objective '' (oneVarIP B).relaxation.feasible) B := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [oneVarIP_obj]
    exact ((oneVarIP_rel_feas B x).mp hx).1
  · intro V hV
    have hmem : (![B] : Fin 1 → ℝ) ∈ (oneVarIP B).relaxation.feasible :=
      (oneVarIP_rel_feas B _).mpr ⟨le_rfl, hB⟩
    have := hV ⟨![B], hmem, rfl⟩
    simpa [oneVarIP_obj] using this

-- Strict integrality gap: B = 3/2 gives LP bound 3/2 while IP optimum is 1.
example : (oneVarIP (3 / 2)).relaxation.objective ![1] ≤ 3 / 2 ∧
    (oneVarIP (3 / 2)).relaxation.objective ![1] < 3 / 2 := by
  have h1 := (relaxation_objective_le_of_isLUB (oneVarIP (3 / 2))
    (oneVarIP_isLUB (by norm_num : (0 : ℝ) ≤ 3 / 2))).2 ![1]
  have hfeas : (![1] : Fin 1 → ℝ) ∈ (oneVarIP (3 / 2)).feasible := by
    refine ⟨(oneVarIP_rel_feas _ _).mpr (by norm_num), fun j hj ↦ ?_⟩
    have : j = 0 := Finset.mem_singleton.mp hj
    subst this
    exact ⟨1, by norm_num⟩
  have hmax : IsMaxOn (oneVarIP (3 / 2)).relaxation.objective (oneVarIP (3 / 2)).feasible ![1] := by
    rintro x ⟨hrel, hint⟩
    obtain ⟨k, hk⟩ := hint 0 (Finset.mem_singleton_self 0)
    have ⟨hu, _⟩ := (oneVarIP_rel_feas _ x).mp hrel
    have hk_le : k ≤ 1 := by
      have : (k : ℝ) ≤ 3 / 2 := hk.symm ▸ hu
      by_contra h
      have h2 : (2 : ℤ) ≤ k := by omega
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2
      linarith
    have : (k : ℝ) ≤ 1 := by exact_mod_cast hk_le
    simpa [oneVarIP_obj, ← hk] using this
  refine ⟨h1 hfeas hmax, ?_⟩
  simp [oneVarIP_obj]
  norm_num

-- Zero integrality gap: B = 2 gives LP bound 2 attained at integer point x = 2.
example : (oneVarIP 2).relaxation.objective ![2] ≤ 2 ∧
    (oneVarIP 2).relaxation.objective ![2] = 2 := by
  have hfeas : (![2] : Fin 1 → ℝ) ∈ (oneVarIP 2).feasible := by
    refine ⟨(oneVarIP_rel_feas _ _).mpr (by norm_num), fun j hj ↦ ?_⟩
    have : j = 0 := Finset.mem_singleton.mp hj
    subst this
    exact ⟨2, by norm_num⟩
  have hle := (relaxation_objective_le_of_isLUB (oneVarIP 2)
    (oneVarIP_isLUB (by norm_num : (0 : ℝ) ≤ 2))).1 ![2] hfeas
  exact ⟨hle, by simp [oneVarIP_obj]⟩

-- 2-variable mixed-integer program: max (2 x₀ + x₁) with x₀ ≤ 3/2, x₁ ≤ 2,
-- x₀ ∈ ℤ, and x₁ ∈ ℝ.
private noncomputable def mixedIP : MixedIntegerLinearProgram 2 2 where
  relaxation := { c := ![2, 1], b := ![3 / 2, 2], A := !![1, 0; 0, 1] }
  integralCoordinates := {0}

private theorem mixedIP_obj (x : Fin 2 → ℝ) :
    mixedIP.relaxation.objective x = 2 * x 0 + x 1 := by
  simp [mixedIP, LinearProgram.objective, dotProduct, Fin.sum_univ_two]

-- Apply the theorem at a feasible point with fractional continuous coordinate (1, 3/2).
example : mixedIP.relaxation.objective ![1, 3 / 2] ≤ 5 := by
  have hU : IsLUB (mixedIP.relaxation.objective '' mixedIP.relaxation.feasible) 5 := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, ⟨hA, _⟩, rfl⟩
      have h0 : x 0 ≤ 3 / 2 := by
        simpa [mixedIP, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hA 0
      have h1 : x 1 ≤ 2 := by
        simpa [mixedIP, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hA 1
      rw [mixedIP_obj]; linarith
    · intro V hV
      have hmem : (![3 / 2, 2] : Fin 2 → ℝ) ∈ mixedIP.relaxation.feasible := by
        refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
        · fin_cases i <;> simp [mixedIP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · fin_cases j <;> norm_num
      have := hV ⟨![3 / 2, 2], hmem, rfl⟩
      rw [mixedIP_obj] at this
      norm_num at this
      exact this
  have hfeas : (![1, 3 / 2] : Fin 2 → ℝ) ∈ mixedIP.feasible := by
    refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun j hj ↦ ?_⟩
    · fin_cases i
      · simp [mixedIP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
      · simp [mixedIP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · fin_cases j <;> norm_num
    · have : j = 0 := Finset.mem_singleton.mp hj
      subst this
      exact ⟨1, by norm_num⟩
  exact (relaxation_objective_le_of_isLUB mixedIP hU).1 ![1, 3 / 2] hfeas

-- Negative test: U = 1 is not an upper bound of the LP relaxation for oneVarIP 2
-- (and x = 2 violates obj ≤ 1); this does not test whether leastness is necessary.
example : ¬IsLUB ((oneVarIP 2).relaxation.objective '' (oneVarIP 2).relaxation.feasible) 1 ∧
    ¬((oneVarIP 2).relaxation.objective ![2] ≤ 1) := by
  constructor
  · intro hU
    have hmem : (![2] : Fin 1 → ℝ) ∈ (oneVarIP 2).relaxation.feasible :=
      (oneVarIP_rel_feas 2 _).mpr (by norm_num)
    have := hU.1 ⟨![2], hmem, rfl⟩
    simp [oneVarIP_obj] at this
  · simp [oneVarIP_obj]
