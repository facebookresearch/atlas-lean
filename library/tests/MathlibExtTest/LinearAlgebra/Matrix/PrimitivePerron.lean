/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PrimitivePerron
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the primitive Perron projection -/

open Matrix Filter Topology

private abbrev A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; 1, 1]

private theorem prim : A.IsPrimitive := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  · refine ⟨2, by norm_num, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> norm_num [A, sq, Matrix.mul_apply, Fin.sum_univ_two]

-- A has a zero entry and is not stochastic. The off-diagonal entries of its limiting
-- projection are different, so this checks the order of the left and right eigenvectors.
example : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k • A ^ k) atTop
    (𝓝 (!![1/3, 2/3; 1/3, 2/3] : Matrix (Fin 2) (Fin 2) ℝ)) := by
  obtain ⟨r, u, v, _, _, hu, hv, hAu, hvA, hsum, hdot, _, _, hlim⟩ :=
    prim.exists_perron_projection
  have h0 := congrFun hvA 0
  have h1 := congrFun hvA 1
  simp [A, vecMul, dotProduct, Fin.sum_univ_two] at h0 h1
  have hr : r = 2 := by
    have hpos := add_pos (hv 0) (hv 1)
    apply (mul_right_cancel₀ hpos.ne' : _ * (v 0 + v 1) = _ → _)
    nlinarith
  subst r
  have hu0 := congrFun hAu 0
  simp [A, mulVec, dotProduct, Fin.sum_univ_two] at hu0
  rw [Fin.sum_univ_two] at hsum
  have u0 : u 0 = 1/2 := by linarith
  have u1 : u 1 = 1/2 := by linarith
  simp only [dotProduct, Fin.sum_univ_two, u0, u1] at hdot
  have v0 : v 0 = 2/3 := by linarith
  have v1 : v 1 = 4/3 := by linarith
  convert hlim using 2
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [vecMulVec_apply, u0, u1, v0, v1]

-- Order one is not excluded: the normalization fixes both vectors.
example (M : Matrix Unit Unit ℝ) (h : M.IsPrimitive) :
    ∃ r : ℝ, 0 < r ∧ Tendsto (fun k : ℕ ↦ r⁻¹ ^ k • M ^ k) atTop (𝓝 1) := by
  obtain ⟨r, u, v, hr, _, _, _, _, _, hsum, hdot, _, _, hlim⟩ := h.exists_perron_projection
  refine ⟨r, hr, ?_⟩
  have hproj : vecMulVec u v = 1 := by
    ext i j
    cases i; cases j
    simpa [dotProduct, vecMulVec_apply, mul_comm] using hdot
  rwa [hproj] at hlim
